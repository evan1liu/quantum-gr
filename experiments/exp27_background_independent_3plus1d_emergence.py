"""Exp 27: Background-Independent 3+1D Emergence (Lorentzian IKKT Matrix Model) & Computational-Spacetime Predictions Map."""
from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Dict, List
import numpy as np
from scipy.integrate import quad

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(ROOT, "plots", "exp27_background_independent_3plus1d_emergence.png")
DATA_PATH = os.path.join(ROOT, "results", "exp27_data.json")
rlist = lambda a, d=6: [round(float(v), d) for v in a]

def load_exp(n: int) -> Dict[str, Any]:
    with open(os.path.join(ROOT, "results", f"exp{n}_data.json"), "r", encoding="utf-8") as fh:
        return json.load(fh)

def herm_traceless(x: np.ndarray) -> np.ndarray:
    n_mat = x.shape[-1]
    h = 0.5 * (x + np.conj(np.swapaxes(x, -1, -2)))
    return h - (np.trace(h, axis1=-2, axis2=-1) / n_mat)[:, None, None] * np.eye(n_mat)[None, :, :]

def rand_herm(rng: np.random.Generator, shape: tuple[int, int, int]) -> np.ndarray:
    z = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    return 0.5 * (z + np.conj(np.swapaxes(z, -1, -2))) / math.sqrt(2.0)

def commutators(a_mat: np.ndarray) -> np.ndarray:
    ab = a_mat[:, None] @ a_mat[None, :]
    return ab - np.swapaxes(ab, 0, 1)

def ikkt_action(a_mat: np.ndarray, da2: np.ndarray, bt: float, bs: float, mu: float) -> float:
    comm = commutators(a_mat)
    s_m = float(np.real(3j * mu * np.trace(a_mat[0] @ comm[1, 2]))) if mu != 0.0 else 0.0
    return bt * float(np.sum(da2[None, :, :] * (np.abs(a_mat) ** 2))) + 0.5 * bs * float(np.sum(np.abs(comm) ** 2)) + s_m

def ikkt_grad(a_mat: np.ndarray, da2: np.ndarray, bt: float, bs: float, mu: float) -> np.ndarray:
    comm = commutators(a_mat)
    g = 2.0 * bt * da2[None, :, :] * a_mat + 2.0 * bs * np.sum(comm @ a_mat[None, :] - a_mat[None, :] @ comm, axis=1)
    if mu != 0.0:
        g[:3] += 3j * mu * np.stack([comm[1, 2], comm[2, 0], comm[0, 1]])
    return herm_traceless(g)

def project_sphere(a_mat: np.ndarray, target_norm2: float) -> np.ndarray:
    h = herm_traceless(a_mat)
    return h * math.sqrt(target_norm2 / max(float(np.sum(np.abs(h) ** 2)), 1e-30))

def sample_ikkt(rng: np.random.Generator, da2: np.ndarray, alpha: np.ndarray,
                bt: float, bs: float, mu: float, steps: int, dt: float, l2: float = 4.0) -> Dict[str, Any]:
    """Equilibrate N=16, d=6 traceless Hermitian matrices under overdamped Langevin + spherical projection."""
    n_mat, d_sp, n_blk = len(alpha), 6, 4
    sep = np.abs(np.arange(n_mat)[:, None] - np.arange(n_mat)[None, :])
    a_mat = project_sphere(rand_herm(rng, (d_sp, n_mat, n_mat)), n_mat * l2)
    eigs_h, band_h, r2t_h = [], [], []
    for s in range(steps):
        g = ikkt_grad(a_mat, da2, bt, bs, mu)
        a_mat = project_sphere(a_mat - dt * g + math.sqrt(2.0 * dt) * rand_herm(rng, (d_sp, n_mat, n_mat)), n_mat * l2)
        if s >= steps // 2 and s % 10 == 0:
            af = a_mat.reshape(d_sp, -1)
            eigs_h.append(np.sort(np.linalg.eigvalsh(np.real(af @ af.conj().T) / n_mat))[::-1])
            p_mat = np.mean(np.abs(a_mat) ** 2, axis=0)
            band_h.append([float(np.mean(p_mat[sep == k])) for k in range(n_mat)])
            r2t_h.append([float(np.sum(np.abs(a_mat[:, i:i + n_blk, i:i + n_blk]) ** 2) / n_blk) for i in range(n_mat - n_blk + 1)])
    eigs, band, r2t = np.mean(eigs_h, axis=0), np.mean(band_h, axis=0), np.mean(r2t_h, axis=0)
    return {
        "bt": bt, "bs": bs, "mu_cs": mu, "steps": steps, "dt": dt, "eigenvalues": rlist(eigs, 5),
        "eig_sum": float(np.sum(eigs)), "ratio_1_over_2": float(eigs[0] / max(eigs[1], 1e-12)),
        "ratio_3d_over_extra": float(np.mean(eigs[:3]) / max(np.mean(eigs[3:]), 1e-12)),
        "isotropy_3d_spread": float((eigs[0] - eigs[2]) / max(eigs[1], 1e-12)),
        "band_power": [float(v) for v in band], "locality_p0_over_p8": float(band[0] / max(band[8], 1e-15)),
        "t_blocks": rlist([float(np.mean(alpha[i:i + n_blk])) for i in range(n_mat - n_blk + 1)], 4),
        "r2_of_t": rlist(r2t, 4), "final_action": ikkt_action(a_mat, da2, bt, bs, mu),
    }

def run_part_a() -> Dict[str, Any]:
    """Part A: Pure bosonic 1+1D collapse vs Myers SU(2)-stabilized 3+1D emergence in Lorentzian IKKT."""
    rng, n_mat, d_sp, l2, bt, bs = np.random.default_rng(27), 16, 6, 4.0, 4.0, 12.0
    alpha = np.polynomial.hermite.hermgauss(n_mat)[0]
    alpha = 2.5 * alpha / float(np.max(np.abs(alpha)))
    da2 = (alpha[:, None] - alpha[None, :]) ** 2
    a_chk = project_sphere(rand_herm(rng, (d_sp, n_mat, n_mat)), n_mat * l2)
    h_chk = project_sphere(rand_herm(rng, (d_sp, n_mat, n_mat)), 1.0)
    eps = 1e-6
    fd = (ikkt_action(a_chk + eps * h_chk, da2, bt, bs, 36.0) - ikkt_action(a_chk - eps * h_chk, da2, bt, bs, 36.0)) / (2.0 * eps)
    an = float(np.real(np.sum(np.conj(ikkt_grad(a_chk, da2, bt, bs, 36.0)) * h_chk)))
    bosonic = sample_ikkt(rng, da2, alpha, bt=bt, bs=bs, mu=0.0, steps=2600, dt=1.5e-3, l2=l2)
    myers_3d = sample_ikkt(rng, da2, alpha, bt=bt, bs=bs, mu=36.0, steps=2600, dt=6.0e-4, l2=l2)
    return {
        "N": n_mat, "d_spatial": d_sp, "L2": l2, "alpha_time": rlist(alpha, 5),
        "grad_fd_rel_err": abs(fd - an) / max(abs(fd), 1e-30),
        "bosonic_mu0": bosonic, "myers_3plus1d": myers_3d,
        "epistemic_note": (
            "Pure bosonic IKKT (mu_cs=0) collapses to 1+1D; 3D Myers Chern-Simons stabilizes isotropic 3+1D "
            "(lambda_1~lambda_2~lambda_3 >> extra), while exact SO(9)->SO(3) in full 10D IKKT requires the "
            "supersymmetric Majorana-Weyl fermionic Pfaffian (open complex-phase sign problem at large N)."
        ),
    }

def run_part_b() -> Dict[str, Any]:
    """Part B: QCA GRB 090510 dispersion, Lloyd/Holometer info budget, and Unified Exp 1-27 Falsifiability Scorecard."""
    c_m, hbar, g_n, gev, mpc = 2.99792458e8, 1.054571817e-34, 6.67430e-11, 1.602176634e-10, 3.085677581491367e22
    l_p = math.sqrt(hbar * g_n / (c_m ** 3))
    m_p_gev = math.sqrt(hbar * c_m / g_n) * (c_m ** 2) / gev
    h0, om_m, om_l, z_grb, e_grb, dt_bound = 67.4e3 / mpc, 0.315, 0.685, 0.903, 31.0, 0.859
    i_1 = quad(lambda zp: (1.0 + zp) / math.sqrt(om_m * (1.0 + zp) ** 3 + om_l), 0.0, z_grb, epsrel=1e-12)[0]
    i_2 = quad(lambda zp: ((1.0 + zp) ** 2) / math.sqrt(om_m * (1.0 + zp) ** 3 + om_l), 0.0, z_grb, epsrel=1e-12)[0]
    e_grid = np.geomspace(0.1, 100.0, 80)
    dt_n1_grid, dt_n2_grid = (1.0 / h0) * (e_grid / m_p_gev) * i_1, (1.5 / h0) * ((e_grid / m_p_gev) ** 2) * i_2
    dt_n1_grb, dt_n2_grb = (1.0 / h0) * (e_grb / m_p_gev) * i_1, (1.5 / h0) * ((e_grb / m_p_gev) ** 2) * i_2

    l_h = c_m / h0
    i_h_bits = math.pi * ((l_h / l_p) ** 2)
    i_dot_max = (c_m ** 4) * l_h / (math.pi * g_n * hbar)
    h_hogan, h_holo, h_quad = math.sqrt(l_p / 40.0), 1e-21, l_p / 40.0

    e12, e13, e15, e16 = load_exp(12), load_exp(13), load_exp(15), load_exp(16)
    e21, e23, e24 = load_exp(21), load_exp(23), load_exp(24)
    scorecard: List[Dict[str, Any]] = [
        {"name": "CPS Lattice LIV (Exp 21)", "dex": float(e21["part_a_cps"]["fine_tuning_orders"]), "status": "FALSIFIED"},
        {"name": "Naive Verlinde Saturn (Exp 12/14)", "dex": float(e12["part_a"]["solar_system_audit"]["saturn"]["verlinde_violation_dex"]), "status": "FALSIFIED"},
        {"name": "Maggiore RR LLR (Exp 13)", "dex": math.log10(float(e13["part_b"]["rr_llr_violation_factor"])), "status": "FALSIFIED"},
        {"name": "Linear n=1 CA GRB 090510 (Exp 27)", "dex": math.log10(dt_n1_grb / dt_bound), "status": "FALSIFIED"},
        {"name": "GRANIT Neutron WEP (Exp 23)", "dex": math.log10(float(e23["part_b_wep"]["e1_neutron_pev"]) / 1.407), "status": "MEASURED"},
        {"name": "DESI/Euclid Swampland vs RT (Exp 16/24)", "dex": 0.0, "status": "ACTIVE TEST",
         "note": f"w0(lam=0.8)={e24['part_b_swampland']['runs']['0.8']['w0']:.3f} vs RT w0={e16['part_b']['rt_w0']:.3f}"},
        {"name": "BMV Cryo Entanglement (Exp 15)", "dex": math.log10(float(e15["part_a"]["peak_concurrence_cryo"])), "status": "NEXT-GEN LAB"},
        {"name": "Quadratic n=2 QCA GRB (Exp 27)", "dex": math.log10(dt_n2_grb / dt_bound), "status": "PASSES UV"},
    ]
    return {
        "grb_090510": {
            "z": z_grb, "E_GeV": e_grb, "dt_bound_s": dt_bound, "M_P_GeV": m_p_gev, "I1": i_1, "I2": i_2,
            "dt_n1_s": dt_n1_grb, "dt_n2_s": dt_n2_grb, "E_QG1_bound_over_MP": dt_n1_grb / dt_bound,
            "n1_falsified": dt_n1_grb > dt_bound, "n2_passes": dt_n2_grb < dt_bound, "E_grid_GeV": rlist(e_grid, 4),
            "dt_n1_grid_s": [float(v) for v in dt_n1_grid], "dt_n2_grid_s": [float(v) for v in dt_n2_grid],
        },
        "cosmic_info_holometer": {
            "L_H_m": l_h, "l_P_m": l_p, "I_H_bits": i_h_bits, "log10_I_H": math.log10(i_h_bits),
            "I_dot_max_ML_ops_s": i_dot_max, "total_ops_hubble": i_dot_max / h0, "rho_ckn_over_obs": 1.0 / om_l,
            "h_hogan_40m": h_hogan, "h_holometer_bound": h_holo, "hogan_over_bound": h_hogan / h_holo,
            "h_quad_40m": h_quad, "hogan_falsified": h_hogan > h_holo,
        },
        "scorecard": scorecard,
    }

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1160,
                 suptitle="Exp 27: Background-Independent 3+1D Matrix Emergence & Experimental Falsifiability Map",
                 subtitle="Lorentzian IKKT Matrix Model (N=16, d=6, Zero Pre-Existing Manifold) | QCA GRB 090510 & Unified Exp 1–27 Scorecard")
    bos, my, ks = pa["bosonic_mu0"], pa["myers_3plus1d"], np.arange(pa["N"], dtype=float)
    ax0 = Axes("(a) Lorentzian IKKT: Emergent Band-Diagonal Locality", "Temporal Matrix Separation k = |a − b|  (Eigenbasis of A_0)",
               "Mean Off-Diagonal Power  P(k) = ⟨|(A_i)_ab|²⟩", ylog=True, xlim=(-0.4, 15.4), ylim=(1e-4, 1.2))
    ax0.plot(ks, np.maximum(bos["band_power"], 1e-6), color="coral", dashed=True, marker="o", marker_size=5.5, width=3, label=f"Pure Bosonic (μ=0): P(0)/P(8) = {bos['locality_p0_over_p8']:.1f}×")
    ax0.plot(ks, np.maximum(my["band_power"], 1e-6), color="cyan", marker="D", marker_size=5.5, width=4, label=f"Myers 3+1D (μ=36): P(0)/P(8) = {my['locality_p0_over_p8']:.1f}×")
    ax0.note(0.03, 0.28, f"Lorentzian kinetic Tr(−[A_0, A_i]²) enforces\nemergent causal locality around diagonal k = 0!\nExact grad check: rel err = {pa['grad_fd_rel_err']:.1e}", color="white")

    ax1 = Axes("(b) Spontaneous Dimensional Emergence: 6 Spatial Eigenvalues", "Spatial Eigenvalue Rank  k = 1 … 6   (T_ij = (1/N) Tr(A_i A_j))",
               "Spatial Extent Eigenvalue  λ_k   (Σ λ_k = L² = 4)", xlim=(0.4, 6.6), ylim=(0.0, 3.6))
    ax1.axvline(3.5, color="gold", dashed=True, label="3+1D Split (3 Expanded vs 3 Compact)")
    for k in range(6):
        x, hb, hm = float(k + 1), bos["eigenvalues"][k], my["eigenvalues"][k]
        ax1.fill_between([x - 0.34, x - 0.03], [0.0, 0.0], [hb, hb], color="coral", alpha=215)
        ax1.fill_between([x + 0.03, x + 0.34], [0.0, 0.0], [hm, hm], color="cyan", alpha=225)
    ax1.plot([], [], color="coral", width=8, label=f"Pure Bosonic (μ=0): 1D Collapse (λ₁/λ₂={bos['ratio_1_over_2']:.1f}×)")
    ax1.plot([], [], color="cyan", width=8, label=f"Myers SU(2) (μ=36): 3+1D (3D/extra={my['ratio_3d_over_extra']:.1f}×)")
    ax1.note(0.97, 0.64, f"Myers 3D: λ₁..₃ = {my['eigenvalues'][0]:.2f}, {my['eigenvalues'][1]:.2f}, {my['eigenvalues'][2]:.2f}\nR²(t) range (n=4 blocks): [{min(my['r2_of_t']):.2f}, {max(my['r2_of_t']):.2f}]\nHonest: Full 10D SO(9)→SO(3) needs SUSY Pfaffian!", color="emerald", align="right")

    grb, info = pb["grb_090510"], pb["cosmic_info_holometer"]
    eg = np.array(grb["E_grid_GeV"])
    ax2 = Axes("(c) QCA Dispersion Test vs. Fermi-LAT GRB 090510 (z = 0.903)", "Photon Energy E  [GeV]",
               "Cosmological Arrival Lag  Δt(E)  [seconds]", xlog=True, ylog=True, xlim=(0.1, 100.0), ylim=(1e-22, 2e2))
    ax2.legend_loc = "lower right"
    ax2.axhline(grb["dt_bound_s"], color="gold", dashed=True, label="Fermi-LAT Bound |Δt| < 0.859 s")
    ax2.axvline(grb["E_GeV"], color="slate", dashed=True, label="GRB 090510 Photon E = 31 GeV")
    ax2.plot(eg, grb["dt_n1_grid_s"], color="coral", width=4, label=f"Linear n=1 CA (E_QG=M_P): {grb['dt_n1_s']:.2f} s FALSIFIED")
    ax2.plot(eg, grb["dt_n2_grid_s"], color="emerald", width=4, label=f"Quadratic n=2 QCA (M_P): {grb['dt_n2_s']:.1e} s PASS")
    ax2.scatter([grb["E_GeV"], grb["E_GeV"]], [grb["dt_n1_s"], grb["dt_n2_s"]], color="white", marker="o", marker_size=7.0)
    ax2.note(0.03, 0.62, f"E_QG,1 > {grb['E_QG1_bound_over_MP']:.2f} M_P | I_H = 10^{info['log10_I_H']:.1f} bits\nHolometer rules out Hogan √(l_P/L) by {info['hogan_over_bound']:.0f}×\nCKN DE/obs = {info['rho_ckn_over_obs']:.2f} | Quad strain = {info['h_quad_40m']:.1e}", color="white")

    sc = pb["scorecard"]
    ax3 = Axes("(d) Unified System Predictions Scorecard (Exp 1–27)", "log10( Predicted Signal / Current Experimental Bound )  [dex]",
               "Experiment / Model Channel  (Top → Bottom)", xlim=(-21.0, 22.0), ylim=(0.2, 11.2))
    ax3.legend_loc = "upper left"
    ax3.axvline(0.0, color="white", dashed=True, label="Current Bound (0 dex)")
    cmap = {"FALSIFIED": "coral", "MEASURED": "gold", "ACTIVE TEST": "gold", "NEXT-GEN LAB": "cyan", "PASSES UV": "emerald"}
    for idx, row in enumerate(sc):
        y, v, col = float(len(sc) - idx), row["dex"], cmap[row["status"]]
        vd = 0.0 if abs(v) < 0.005 else v
        if abs(v) >= 0.12:
            ax3.fill_between([min(0.0, v), max(0.0, v)], [y - 0.30, y - 0.30], [y + 0.30, y + 0.30], color=col, alpha=220)
        ax3.scatter([v], [y], color=col, marker="D" if abs(v) < 0.12 else "o", marker_size=7.0)
        y_frac = (y - 0.2) / (11.2 - 0.2) + 0.015
        if v > 0.05:
            ax3.note(0.47, y_frac, f"{row['name']}  ({vd:+.2f})", color=col, align="right", bg=False)
        else:
            ax3.note(0.51, y_frac, f"{row['name']}  ({vd:+.2f})", color=col, align="left", bg=False)
    for col, lbl in [("coral", "FALSIFIED (> 0 dex)"), ("gold", "MEASURED / ACTIVE TEST (~0)"),
                     ("cyan", "NEXT-GEN LAB (BMV)"), ("emerald", "PASSES / DEEP UV")]:
        ax3.plot([], [], color=col, width=8, label=lbl)
    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_part_a(), run_part_b()
    bos, my, grb, info = pa["bosonic_mu0"], pa["myers_3plus1d"], pb["grb_090510"], pb["cosmic_info_holometer"]
    assert pa["grad_fd_rel_err"] < 1e-7 and bos["locality_p0_over_p8"] > 10.0 and my["locality_p0_over_p8"] > 10.0
    assert bos["ratio_1_over_2"] > 2.0 and my["ratio_3d_over_extra"] > 10.0 and my["isotropy_3d_spread"] < 0.20
    assert grb["n1_falsified"] and grb["n2_passes"] and grb["E_QG1_bound_over_MP"] > 1.2
    assert info["hogan_falsified"] and info["h_quad_40m"] < 1e-35
    make_plot(pa, pb)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp27_background_independent_3plus1d_emergence", "part_a_ikkt": pa, "part_b_predictions": pb}, fh, separators=(",", ":"))
    print(f"Exp 27 done in {time.perf_counter()-t0:.2f}s | grad_err={pa['grad_fd_rel_err']:.2e}")
    print(f"Bosonic (mu=0): eigs={bos['eigenvalues']} | 1D={bos['ratio_1_over_2']:.2f}x | P0/P8={bos['locality_p0_over_p8']:.1f}x")
    print(f"Myers  (mu=36): eigs={my['eigenvalues']} | 3D/ex={my['ratio_3d_over_extra']:.1f}x | iso={my['isotropy_3d_spread']:.3f} | P0/P8={my['locality_p0_over_p8']:.1f}x")
    print(f"GRB 090510: dt_n1={grb['dt_n1_s']:.3f}s (E_QG1>{grb['E_QG1_bound_over_MP']:.2f}M_P) | dt_n2={grb['dt_n2_s']:.2e}s | I_H=10^{info['log10_I_H']:.2f} | Hogan={info['hogan_over_bound']:.0f}x")

if __name__ == "__main__":
    main()
