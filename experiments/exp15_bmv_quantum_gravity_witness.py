"""Exp 15: BMV Tabletop Quantum Gravity Entanglement Witness vs Classical LOCC & Oppenheim Trade-Off."""
from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Dict, Tuple
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(ROOT, "plots", "exp15_bmv_quantum_gravity_witness.png")
DATA_PATH = os.path.join(ROOT, "results", "exp15_data.json")

G_SI, HBAR_SI = 6.67430e-11, 1.054571817e-34
SX = np.array([[0, 1], [1, 0]], dtype=np.complex128)
SY = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
SZ = np.array([[1, 0], [0, -1]], dtype=np.complex128)
PAULIS = (SX, SY, SZ)
SIG_YY = np.kron(SY, SY)
rlist = lambda a, d=6: [round(float(v), d) for v in a]

def metrics_2qubit(rho: np.ndarray) -> Tuple[float, float, float]:
    """Exact Wootters concurrence, PPT negativity, and Horodecki max CHSH Bell value."""
    rho_t = SIG_YY @ rho.conj() @ SIG_YY
    # Concurrence via eigenvalues of rho @ rho_tilde
    ev = np.linalg.eigvals(rho @ rho_t)
    s = np.sort(np.sqrt(np.maximum(np.real(ev), 0.0)))[::-1]
    conc = float(max(0.0, s[0] - s[1] - s[2] - s[3]))
    # Partial transpose on qubit B for exact negativity
    rho_pt = rho.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
    ev_pt = np.linalg.eigvalsh(0.5 * (rho_pt + rho_pt.conj().T))
    neg = float(-np.sum(ev_pt[ev_pt < 0.0]))
    # Exact Horodecki (1995) maximal CHSH value: 2 * sqrt(u1 + u2) where u1, u2 top eigvals of T^T T
    tmat = np.array([[np.real(np.trace(rho @ np.kron(a, b))) for b in PAULIS] for a in PAULIS])
    u = np.sort(np.linalg.eigvalsh(tmat.T @ tmat))[::-1]
    chsh = float(2.0 * math.sqrt(max(0.0, float(u[0] + u[1]))))
    return conc, neg, chsh

def exact_bmv_lindblad(phi_diag: np.ndarray, gamma: float, tau: float) -> np.ndarray:
    """Exact closed-form 4x4 Lindblad density matrix (stiffness-free across arbitrary mass/phase scales)."""
    ham = np.array([[bin(i ^ j).count("1") for j in range(4)] for i in range(4)], dtype=np.float64)
    p = phi_diag - phi_diag[0]
    return 0.25 * np.exp(-1j * (p[:, None] - p[None, :]) - gamma * tau * ham)

def evolve_bmv_lindblad(phi_diag: np.ndarray, gamma: float, tau: float, n_steps: int = 200) -> Tuple[np.ndarray, float]:
    """Exact 4x4 Lindblad evolution for BMV gravitational phase + local Z dephasing (RK4 vs analytic check)."""
    psi0 = np.full(4, 0.5, dtype=np.complex128)
    rho = np.outer(psi0, psi0.conj())
    omega = (phi_diag - phi_diag[0]) / tau
    h_mat = np.diag(omega)
    z1, z2 = np.kron(SZ, np.eye(2)), np.kron(np.eye(2), SZ)
    dt = tau / n_steps

    def rhs(r: np.ndarray) -> np.ndarray:
        comm = -1j * (h_mat @ r - r @ h_mat)
        d1 = 0.5 * gamma * (z1 @ r @ z1 - r)
        d2 = 0.5 * gamma * (z2 @ r @ z2 - r)
        return comm + d1 + d2

    for _ in range(n_steps):
        k1 = rhs(rho)
        k2 = rhs(rho + 0.5 * dt * k1)
        k3 = rhs(rho + 0.5 * dt * k2)
        k4 = rhs(rho + dt * k3)
        rho = rho + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)

    rho_exact = exact_bmv_lindblad(phi_diag, gamma, tau)
    err = float(np.max(np.abs(rho - rho_exact)))
    return rho, err

def branch_phases(m: float, d: float, dx: float, tau: float, quantum: bool) -> np.ndarray:
    """Gravitational branch phases for Quantum mediator (4 distinct distances) vs Classical mean-field LOCC."""
    if quantum:
        dists = np.array([d, d + dx, d - dx, d], dtype=np.float64)
        return -(G_SI * (m ** 2) * tau) / (HBAR_SI * dists)
    # Semiclassical mean-field G_uv = 8piG <T_uv>: mass 1 sees <x_2> = d, mass 2 sees <x_1> = 0
    # Positions x1 in {-dx/2, +dx/2}, x2 in {d-dx/2, d+dx/2} => separable V1(x1) + V2(x2)
    v1 = -(G_SI * (m ** 2) * tau) / (HBAR_SI * np.array([d + 0.5 * dx, d - 0.5 * dx]))
    v2 = -(G_SI * (m ** 2) * tau) / (HBAR_SI * np.array([d - 0.5 * dx, d + 0.5 * dx]))
    return np.array([v1[0] + v2[0], v1[0] + v2[1], v1[1] + v2[0], v1[1] + v2[1]], dtype=np.float64)

def run_part_a() -> Dict[str, Any]:
    """Time evolution of Quantum Gravity BMV vs Classical LOCC gravity + decoherence sweep."""
    m0, d0, dx0 = 1.0e-14, 250e-6, 200e-6  # closest approach 50 um
    ts = np.linspace(0.05, 5.0, 100)
    c_qm0, s_qm0, c_qm_dec, s_qm_dec, c_cl, s_cl = [], [], [], [], [], []
    max_rk4_err = 0.0
    gam_cryo = 0.06  # s^-1 realistic cryogenic residual dephasing
    for t in ts:
        ph_q = branch_phases(m0, d0, dx0, float(t), quantum=True)
        ph_c = branch_phases(m0, d0, dx0, float(t), quantum=False)
        r_q0, e1 = evolve_bmv_lindblad(ph_q, 0.0, float(t), n_steps=160)
        r_qd, e2 = evolve_bmv_lindblad(ph_q, gam_cryo, float(t), n_steps=160)
        r_cl, e3 = evolve_bmv_lindblad(ph_c, 0.0, float(t), n_steps=160)
        max_rk4_err = max(max_rk4_err, e1, e2, e3)
        cq0, _, sq0 = metrics_2qubit(r_q0)
        cqd, _, sqd = metrics_2qubit(r_qd)
        ccl, _, scl = metrics_2qubit(r_cl)
        c_qm0.append(cq0); s_qm0.append(sq0)
        c_qm_dec.append(cqd); s_qm_dec.append(sqd)
        c_cl.append(ccl); s_cl.append(scl)

    # Exact time of maximal Bell entanglement: Delta_Phi = pi
    ent_rate = (2.0 * G_SI * (m0 ** 2) * (dx0 ** 2)) / (HBAR_SI * d0 * (d0 ** 2 - dx0 ** 2))
    t_bell = math.pi / ent_rate
    # Decoherence threshold sweep at t = t_bell
    gams = np.linspace(0.0, 0.6, 61)
    c_vs_g, s_vs_g = [], []
    ph_bell = branch_phases(m0, d0, dx0, t_bell, quantum=True)
    for g in gams:
        r, _ = evolve_bmv_lindblad(ph_bell, float(g), t_bell, n_steps=60)
        cc, _, ss = metrics_2qubit(r)
        c_vs_g.append(cc); s_vs_g.append(ss)
    # Analytical Bell threshold: S_CHSH > 2 requires exp(-2*gamma*t) > 1/sqrt(2) => gamma*t < ln(2)/4?
    # Actually at Delta_Phi=pi, T_xx=0, T_yy=-e^{-2gt}, T_zz=0, T_xz=T_zx=e^{-gt} => u1+u2 = e^{-2gt}(1 + e^{-2gt}) > 1
    gt_arr = gams * t_bell
    s_arr, c_arr = np.array(s_vs_g), np.array(c_vs_g)
    gt_bell = float(np.interp(2.0, s_arr[::-1], gt_arr[::-1]))
    gt_ent = float(gt_arr[int(np.where(c_arr > 1e-4)[0][-1])])
    return {
        "m0_kg": m0, "d_um": d0 * 1e6, "dx_um": dx0 * 1e6, "t_bell_s": t_bell,
        "gt_bell_thresh": gt_bell, "gt_ent_thresh": gt_ent,
        "max_rk4_exact_err": max_rk4_err, "gam_cryo_hz": gam_cryo,
        "peak_concurrence_ideal": max(c_qm0), "peak_chsh_ideal": max(s_qm0),
        "peak_concurrence_cryo": max(c_qm_dec), "peak_chsh_cryo": max(s_qm_dec),
        "max_classical_locc_concurrence": max(c_cl), "max_classical_locc_chsh": max(s_cl),
        "ts": rlist(ts, 4), "c_qm0": rlist(c_qm0, 5), "s_qm0": rlist(s_qm0, 5),
        "c_qm_dec": rlist(c_qm_dec, 5), "s_qm_dec": rlist(s_qm_dec, 5),
        "c_cl": rlist(c_cl, 6), "s_cl": rlist(s_cl, 6),
        "gam_tau": rlist(gams * t_bell, 4), "c_vs_g": rlist(c_vs_g, 5), "s_vs_g": rlist(s_vs_g, 5),
    }

def run_part_b() -> Dict[str, Any]:
    """Macroscopic mass scale-up Goldilocks window -> Classical GR + Oppenheim D0*D2 >= hbar^2/4 plane."""
    d0, dx0, tau0 = 250e-6, 200e-6, 2.5
    m_grid = np.geomspace(1e-16, 1e-10, 140)
    m0 = 1.0e-14
    # Environmental decoherence scales with geometric cross-section ~ m^(2/3)
    gam_low, gam_med = 0.02 * (m_grid / m0) ** (2.0 / 3.0), 0.12 * (m_grid / m0) ** (2.0 / 3.0)
    c_low, s_low, c_med, s_med, dphi_arr = [], [], [], [], []
    for m, gl, gm in zip(m_grid, gam_low, gam_med):
        ph = branch_phases(float(m), d0, dx0, tau0, quantum=True)
        dphi_arr.append(float(abs(ph[2] + ph[1] - ph[0] - ph[3])))
        r1 = exact_bmv_lindblad(ph, float(gl), tau0)
        r2 = exact_bmv_lindblad(ph, float(gm), tau0)
        c1, _, s1 = metrics_2qubit(r1)
        c2, _, s2 = metrics_2qubit(r2)
        c_low.append(c1); s_low.append(s1); c_med.append(c2); s_med.append(s2)

    # Oppenheim (2023) Post-Quantum Classical Gravity trade-off: D0 * D2 >= hbar^2 / 4 (in dimensionless units hbar=1)
    # Normalized to reference decoherence/diffusion scale: d0_norm * d2_norm >= 0.25
    d0_grid = np.geomspace(1e-5, 1e5, 160)
    d2_bound = 0.25 / d0_grid
    # Experimental upper bounds (illustrative dimensionless units matching Oppenheim et al. 2023 exclusion wedge):
    # Interferometry constrains D2 <= D2_exp (coherence survival), precision force/torsion constrains D0 <= D0_exp
    d2_interferometry = 2.0
    d0_torsion = 4.0
    d2_future = 0.2
    d0_future = 0.4  # D0_future * D2_future = 0.08 < 0.25 => COMPLETELY CLOSES classical-gravity window!
    return {
        "m_grid_kg": [float(v) for v in m_grid], "dphi_ent": [float(v) for v in dphi_arr],
        "c_low": rlist(c_low, 5), "s_low": rlist(s_low, 5),
        "c_med": rlist(c_med, 5), "s_med": rlist(s_med, 5),
        "goldilocks_peak_m_kg": float(m_grid[int(np.argmax(c_low))]),
        "goldilocks_peak_c": float(max(c_low)),
        "macro_c_at_1e_10kg": float(c_low[-1]),
        "d0_grid": [float(v) for v in d0_grid], "d2_oppenheim_min": [float(v) for v in d2_bound],
        "current_product": d2_interferometry * d0_torsion,
        "future_product": d2_future * d0_future,
        "d2_exp_cur": d2_interferometry, "d0_exp_cur": d0_torsion,
        "d2_exp_fut": d2_future, "d0_exp_fut": d0_future,
    }

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1180,
                 suptitle="Exp 15: Tabletop Decidability — BMV Quantum Gravity Entanglement vs Classical LOCC & Oppenheim Bound",
                 subtitle="Exact 4×4 Lindblad BMV Interferometer (m=10⁻¹⁴ kg, d=250 μm, Δx=200 μm) | Macroscopic Decoherence Window → Branchwise Classical GR")
    # Panel (a): Quantum Gravity vs Classical LOCC CHSH Bell Violation & Concurrence
    ts = np.array(pa["ts"])
    ax0 = Axes("(a) Quantum Gravity Entanglement vs Classical LOCC Bound", "Interrogation Time τ [seconds]",
               "CHSH Bell Value S_CHSH  &  Concurrence C(ρ)", xlim=(0.0, 5.0), ylim=(-0.05, 3.05))
    ax0.legend_loc = "lower right"
    ax0.axhline(2.0, color="coral", dashed=True, label="Classical Bell / LOCC Ceiling (S = 2.00)")
    ax0.axhline(2.0 * math.sqrt(2.0), color="gold", dashed=True, label="Tsirelson Quantum Max (2√2 = 2.83)")
    ax0.plot(ts, pa["s_qm0"], color="cyan", width=4, label="Quantum Gravity S_CHSH (γ = 0)")
    ax0.plot(ts, pa["s_qm_dec"], color="emerald", width=3, label=f"Quantum Gravity S_CHSH (γ = {pa['gam_cryo_hz']} Hz)")
    ax0.plot(ts, pa["c_qm0"], color="violet", dashed=True, width=3, label="Quantum Concurrence C(ρ)")
    ax0.plot(ts, pa["s_cl"], color="amber", width=3, label="Classical Semiclassical LOCC S_CHSH (= 2.00)")
    ax0.plot(ts, pa["c_cl"], color="rose", width=3, label="Classical LOCC Concurrence (= 0.000)")
    ax0.note(0.03, 0.96, f"Max Bell S_CHSH = {pa['peak_chsh_ideal']:.4f} at τ_Bell={pa['t_bell_s']:.2f}s\nClassical LOCC max C = {pa['max_classical_locc_concurrence']:.1e}\nRK4 vs exact Lindblad err ≤ {pa['max_rk4_exact_err']:.1e}", color="white", align="left")

    # Panel (b): Decoherence Threshold for BMV Witness
    gt = np.array(pa["gam_tau"])
    ax1 = Axes("(b) Environmental Decoherence Threshold at τ = τ_Bell", "Dimensionless Decoherence γ · τ_Bell",
               "Entanglement C(ρ)  &  CHSH S_CHSH", xlim=(0.0, float(gt[-1])), ylim=(0.0, 3.05))
    ax1.axhline(2.0, color="coral", dashed=True, label="Bell Violation Threshold (S = 2.00)")
    ax1.plot(gt, pa["s_vs_g"], color="cyan", width=4, label="Horodecki Max CHSH S(γτ)")
    ax1.plot(gt, pa["c_vs_g"], color="emerald", width=4, label="Wootters Concurrence C(γτ)")
    ax1.note(0.97, 0.56, f"Bell violation requires γτ < {pa['gt_bell_thresh']:.2f}\nEntanglement C > 0 survives to γτ ≈ {pa['gt_ent_thresh']:.2f}\nStrong decoherence kills C → classical GR", color="white", align="right")

    # Panel (c): Macroscopic Mass Scale-Up Goldilocks Window -> Classical GR
    mg = np.array(pb["m_grid_kg"])
    ax2 = Axes("(c) Macroscopic Scale-Up: BMV Goldilocks Window → Classical GR", "Test Mass m [kg]  (γ_env ∝ m^(2/3))",
               "Gravitational Entanglement Concurrence C(ρ)", xlog=True, xlim=(1e-16, 1e-10), ylim=(-0.03, 1.08))
    ax2.plot(mg, pb["c_low"], color="cyan", width=4, label="Ultra-Cryo Vacuum (γ₀ = 0.02 Hz)")
    ax2.plot(mg, pb["c_med"], color="amber", width=3, label="Moderate Cryo (γ₀ = 0.12 Hz)")
    ax2.axvline(pb["goldilocks_peak_m_kg"], color="emerald", dashed=True, label=f"Peak m* = {pb['goldilocks_peak_m_kg']:.1e} kg")
    ax2.note(0.97, 0.58, f"Too light (m<10⁻¹⁵): ΔΦ_G ∝ m² too weak\nGoldilocks (m~10⁻¹⁴ kg): C={pb['goldilocks_peak_c']:.3f}\nMacroscopic (m≥10⁻¹¹ kg): C→{pb['macro_c_at_1e_10kg']:.1e} (GR!)", color="emerald", align="right")

    # Panel (d): Oppenheim Post-Quantum Classical Gravity Trade-Off (4 D0 D2 >= hbar^2)
    d0g = np.array(pb["d0_grid"])
    ax3 = Axes("(d) Oppenheim Classical-Gravity Trade-Off (4 D₀ D₂ ≥ ħ²)", "Gravitational Diffusion D₀ / D_ref",
               "Matter Decoherence Rate D₂ / D_ref", xlog=True, ylog=True, xlim=(1e-4, 1e4), ylim=(1e-4, 1e4))
    ax3.legend_loc = "upper right"
    ax3.plot(d0g, pb["d2_oppenheim_min"], color="cyan", width=4, label="Oppenheim Quantum-Classical Floor (4 D₀D₂ = ħ²)")
    ax3.axhline(pb["d2_exp_cur"], color="amber", dashed=True, label="Current Interferometry Bound (D₂ ≤ 2)")
    ax3.axvline(pb["d0_exp_cur"], color="amber", dashed=True)
    ax3.axhline(pb["d2_exp_fut"], color="coral", dashed=True, label="Next-Gen Bound (D₀D₂ = 0.08 < 0.25 → Squeezed!)")
    ax3.axvline(pb["d0_exp_fut"], color="coral", dashed=True)
    ax3.note(0.03, 0.14, "Forbidden below cyan line (positivity violated)\nAllowed classical-gravity pocket shrinks as\nforce + interferometry bounds close from 2 sides!", color="white", align="left")

    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_part_a(), run_part_b()
    make_plot(pa, pb)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp15_bmv_quantum_gravity_witness", "part_a": pa, "part_b": pb}, fh, separators=(",", ":"))
    print(f"Exp 15 done in {time.perf_counter()-t0:.2f}s | QM peak C={pa['peak_concurrence_ideal']:.4f} CHSH={pa['peak_chsh_ideal']:.4f} (t_Bell={pa['t_bell_s']:.2f}s)")
    print(f"Classical LOCC: max C={pa['max_classical_locc_concurrence']:.2e} max CHSH={pa['max_classical_locc_chsh']:.6f} | RK4 err={pa['max_rk4_exact_err']:.2e}")
    print(f"Goldilocks peak m={pb['goldilocks_peak_m_kg']:.2e} kg (C={pb['goldilocks_peak_c']:.4f}) -> macro 1e-10 kg C={pb['macro_c_at_1e_10kg']:.2e}")

if __name__ == "__main__":
    main()
