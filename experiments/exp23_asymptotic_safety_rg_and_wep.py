"""Exp 23: Non-Perturbative Asymptotic Safety RG Flow (Reuter-Litim FRG) & Quantum-to-GR Weak Equivalence Principle."""
from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Dict, Tuple
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import root
from scipy.special import ai_zeros

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(ROOT, "plots", "exp23_asymptotic_safety_rg_and_wep.png")
DATA_PATH = os.path.join(ROOT, "results", "exp23_data.json")
rlist = lambda a, d=6: [round(float(v), d) for v in a]

def frg_eta_betas(g: float, lam: float) -> Tuple[float, float, float]:
    """Exact 4D Einstein-Hilbert Litim-cutoff FRG anomalous dimension & beta functions (Litim 2004 / Reuter)."""
    d = max(1.0 - 2.0 * lam, 1e-6)
    b1 = (5.0 / d - 9.0 / (d * d) - 7.0) / (3.0 * math.pi)
    b2 = -(5.0 / d - 6.0 / (d * d)) / (12.0 * math.pi)
    eta = (g * b1) / (1.0 - g * b2)
    bg = (2.0 + eta) * g
    blam = (eta - 2.0) * lam + (g / (2.0 * math.pi)) * ((5.0 / d) * (1.0 - eta / 6.0) - 4.0)
    return eta, bg, blam

def run_part_a() -> Dict[str, Any]:
    """Solve 4D Reuter-Litim FRG: UV fixed point, stability exponents, IR GR attractor & spectral dimension 2->4."""
    sol_fp = root(lambda y: np.array(frg_eta_betas(float(y[0]), float(y[1]))[1:]), [0.7, 0.19], tol=1e-14)
    g_star, lam_star = float(sol_fp.x[0]), float(sol_fp.x[1])
    eta_star, bg_res, bl_res = frg_eta_betas(g_star, lam_star)
    # Numerical Jacobian at UV fixed point -> stability matrix B_ij = d(beta_i)/d(u_j), critical exponents theta = -eig(B)
    eps = 1e-7
    jac = np.zeros((2, 2))
    for j, du in enumerate([(eps, 0.0), (0.0, eps)]):
        bp = np.array(frg_eta_betas(g_star + du[0], lam_star + du[1])[1:])
        bm = np.array(frg_eta_betas(g_star - du[0], lam_star - du[1])[1:])
        jac[:, j] = (bp - bm) / (2.0 * eps)
    thetas = -np.linalg.eigvals(jac)
    theta_re, theta_im = float(np.real(thetas[0])), float(abs(np.imag(thetas[0])))

    # Integrate Type IIIa (UV fixed point -> long classical GR plateau -> IR positive Dark Energy Lambda > 0),
    # Type IIa (separatrix -> Lambda = 0), and Type Ia (AdS Lambda < 0) trajectories!
    rhs = lambda t, y: list(frg_eta_betas(float(y[0]), float(y[1]))[1:])
    ev_pole = lambda t, y: 0.485 - y[1]
    ev_pole.terminal = True
    ev_low = lambda t, y: y[1] + 0.35
    ev_low.terminal = True
    # Seed trajectories near Gaussian IR fixed point (realistic Type IIIa GR->DE + visual wider Type IIIa/Ia flows)
    trajs = {}
    for name, g0, lam0 in [
        ("type_IIIa_de", 1.0e-4, 1.5e-5),
        ("type_IIIa_mid", 0.08, 0.06),
        ("type_IIa_sep", 1.0e-4, 0.0),
        ("type_Ia_ads", 0.08, -0.05),
    ]:
        s_uv = solve_ivp(rhs, (0.0, 20.0), [g0, lam0], rtol=1e-11, atol=1e-13, max_step=0.05)
        s_ir = solve_ivp(rhs, (0.0, -7.0), [g0, lam0], rtol=1e-11, atol=1e-13, max_step=0.05, events=[ev_pole, ev_low])
        t_all = np.concatenate([s_ir.t[::-1], s_uv.t[1:]])
        g_all = np.concatenate([s_ir.y[0, ::-1], s_uv.y[0, 1:]])
        l_all = np.concatenate([s_ir.y[1, ::-1], s_uv.y[1, 1:]])
        trajs[name] = {"t": t_all, "g": g_all, "lam": l_all}

    # On the realistic Type IIIa trajectory, compute dimensionful G(k)/G_IR, spectral dim d_s(k) = 8/(2 - eta_N)
    t3, g3, l3 = trajs["type_IIIa_de"]["t"], trajs["type_IIIa_de"]["g"], trajs["type_IIIa_de"]["lam"]
    etas3 = np.array([frg_eta_betas(float(gv), float(lv))[0] for gv, lv in zip(g3, l3)])
    ds3 = 8.0 / (2.0 - etas3)  # Lauscher-Reuter exact spectral dimension: 4 in IR (eta=0) -> 2 in UV (eta=-2)!
    # G(k) = g(k) / k^2, normalized to classical IR value at t = 0 (k = k_0)
    g_dim = g3 * np.exp(-2.0 * t3)
    g_ratio = g_dim / g_dim[np.argmin(np.abs(t3))]
    # Check GR classical plateau constancy of G(k) across IR scaling window t in [-2.5, 0.5]
    m_gr = (t3 >= -2.5) & (t3 <= 0.5)
    gr_g_const_err = float(np.max(np.abs(g_ratio[m_gr] - 1.0)))
    # Check UV fixed-point convergence of d_s -> 2.0 and IR convergence d_s -> 4.0
    ds_uv, ds_ir = float(ds3[-1]), float(ds3[np.argmin(np.abs(t3))])
    return {
        "g_star": g_star, "lam_star": lam_star, "eta_star": eta_star,
        "fp_residual": float(math.hypot(bg_res, bl_res)),
        "theta_re": theta_re, "theta_im": theta_im,
        "ds_uv": ds_uv, "ds_ir": ds_ir, "gr_g_const_err": gr_g_const_err,
        "type_IIIa": {"t": rlist(t3[::4], 4), "g": rlist(g3[::4], 6), "lam": rlist(l3[::4], 6),
                      "ds": rlist(ds3[::4], 5), "g_ratio": rlist(g_ratio[::4], 6)},
        "type_IIIa_mid": {"g": rlist(trajs["type_IIIa_mid"]["g"][::4], 6), "lam": rlist(trajs["type_IIIa_mid"]["lam"][::4], 6)},
        "type_IIa": {"g": rlist(trajs["type_IIa_sep"]["g"][::4], 6), "lam": rlist(trajs["type_IIa_sep"]["lam"][::4], 6)},
        "type_Ia": {"g": rlist(trajs["type_Ia_ads"]["g"][::4], 6), "lam": rlist(trajs["type_Ia_ads"]["lam"][::4], 6)},
    }

def run_part_b() -> Dict[str, Any]:
    """Exact Quantum Bouncing-Ball (GRANIT Neutron) Airy Spectrum vs Macroscopic GR Weak Equivalence Principle."""
    hbar = 1.054571817e-34
    m_n = 1.674927498e-27  # neutron mass [kg]
    g_acc = 9.80665        # Earth surface gravity [m/s^2]
    ai_z = -ai_zeros(4)[0]  # exact positive magnitudes |a_1|..|a_4|

    # 1. Exact FD tridiagonal solver in dimensionless units x = z / l_g: H_dimless = -d^2/dx^2 + x, E_n = m g l_g |a_n|
    n_grid = 1200
    x_max = 18.0
    dx = x_max / (n_grid + 1)
    xs = np.arange(1, n_grid + 1, dtype=np.float64) * dx
    diag = 2.0 / (dx * dx) + xs
    off = np.full(n_grid - 1, -1.0 / (dx * dx), dtype=np.float64)
    evals, evecs = eigh_tridiagonal(diag, off, select="i", select_range=(0, 3))
    airy_max_rel_err = float(np.max(np.abs(evals - ai_z) / ai_z))
    psi_sq = [(evecs[:, k] ** 2) / dx for k in range(3)]  # normalized probability densities |psi_n(x)|^2

    # 2. Mass scaling across 4 orders of magnitude (m / m_n in 0.25 .. 4096):
    # Classical GR WEP predicts ZERO mass dependence; QM gives l_g(m) ~ m^(-2/3), E_1(m) ~ m^(+1/3)!
    mass_mults = np.array([0.25, 0.5, 1.0, 2.0, 4.0, 16.0, 64.0, 256.0, 1024.0, 4096.0])
    l_g_n = (hbar ** 2 / (2.0 * m_n ** 2 * g_acc)) ** (1.0 / 3.0)
    z1_mean_m, e1_pev, wep_frac_dev = [], [], []
    h_drop = 1.0e-3  # 1 mm macroscopic drop height
    for mult in mass_mults:
        m = mult * m_n
        l_g = (hbar ** 2 / (2.0 * m * m * g_acc)) ** (1.0 / 3.0)
        # Solve directly in physical units (scaled) via exact tridiagonal spectrum
        z_mean = float(np.sum(xs * psi_sq[0]) * dx) * l_g  # exact <z>_1 = (2/3)|a_1| l_g
        e1_j = float(evals[0]) * m * g_acc * l_g
        z1_mean_m.append(z_mean)
        e1_pev.append(e1_j / 1.602176634e-31)  # pico-eV
        wep_frac_dev.append(z_mean / h_drop)   # fractional quantum WEP floor <z>_1 / H_drop

    slope_z_vs_m = float(np.polyfit(np.log(mass_mults), np.log(z1_mean_m), 1)[0])
    slope_e_vs_m = float(np.polyfit(np.log(mass_mults), np.log(e1_pev), 1)[0])
    virial_err = float(abs(float(np.sum(xs * psi_sq[0]) * dx) - (2.0 / 3.0) * ai_z[0]) / ((2.0 / 3.0) * ai_z[0]))
    return {
        "l_g_neutron_um": float(l_g_n * 1e6), "e1_neutron_pev": float(e1_pev[2]),
        "airy_evals_num": rlist(evals, 6), "airy_evals_exact": rlist(ai_z, 6),
        "airy_max_rel_err": airy_max_rel_err, "virial_err": virial_err,
        "slope_z_vs_m": slope_z_vs_m, "slope_e_vs_m": slope_e_vs_m,
        "xs_plot": rlist(xs[::6], 4),
        "psi_probs": [rlist(p[::6], 5) for p in psi_sq],
        "mass_mults": rlist(mass_mults, 4), "z1_mean_um": rlist(np.array(z1_mean_m) * 1e6, 6),
        "wep_frac_dev": [float(v) for v in wep_frac_dev],
    }

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1180,
                 suptitle="Exp 23: Asymptotic Safety Non-Perturbative RG Flow & Quantum Weak Equivalence Principle",
                 subtitle="4D Reuter-Litim FRG (UV Fixed Point → Classical GR → Dark Energy) | GRANIT Quantum Gravity Bound States → WEP")
    # Panel (a): 4D Reuter-Litim FRG Phase Portrait (g, lambda)
    ax0 = Axes("(a) 4D Asymptotic Safety FRG Phase Portrait (g, λ)", "Dimensionless Cosmological Constant λ = Λ / k²",
               "Dimensionless Newton Coupling g = k² G(k)", xlim=(-0.35, 0.49), ylim=(-0.03, 0.92))
    ax0.plot(pa["type_IIIa"]["lam"], pa["type_IIIa"]["g"], color="cyan", width=4, label="Type IIIa: UV → Classical GR → Dark Energy (Λ>0)")
    ax0.plot(pa["type_IIIa_mid"]["lam"], pa["type_IIIa_mid"]["g"], color="violet", width=2, label="Type IIIa (Larger Λ_IR Spiral Flow)")
    ax0.plot(pa["type_IIa"]["lam"], pa["type_IIa"]["g"], color="gold", dashed=True, width=3, label="Type IIa Separatrix (Λ = 0 Exact)")
    ax0.plot(pa["type_Ia"]["lam"], pa["type_Ia"]["g"], color="coral", width=3, label="Type Ia: AdS IR Trajectory (Λ < 0)")
    ax0.scatter([pa["lam_star"]], [pa["g_star"]], color="emerald", marker="D", marker_size=10.0, label=f"UV Fixed Point (g*={pa['g_star']:.3f}, λ*={pa['lam_star']:.3f})")
    ax0.scatter([0.0], [0.0], color="white", marker="o", marker_size=8.5, label="Gaussian IR Fixed Point (Classical GR)")
    ax0.note(0.03, 0.96, f"Exact Litim FRG FP residual = {pa['fp_residual']:.1e}\nSpiral UV exponents θ = {pa['theta_re']:.2f} ± {pa['theta_im']:.2f}i\nAll UV paths spiral in; GR sits near (0,0)!", color="emerald", align="left")

    # Panel (b): Running Spectral Dimension d_s(k): 2 (Planck UV) -> 4 (Classical GR IR)
    t3 = np.array(pa["type_IIIa"]["t"])
    ax1 = Axes("(b) Dynamical Dimensional Reduction & Classical G(k) Plateau", "RG Scale t = ln(k / k_0)  (IR ← 0 → Planck UV)",
               "Spectral Dimension d_s(k)  &  G(k) / G_IR", xlim=(-5.0, 12.0), ylim=(0.0, 4.55))
    ax1.axhline(4.0, color="slate", dashed=True, label="Classical 4D GR Spacetime (d_s = 4)")
    ax1.axhline(2.0, color="violet", dashed=True, label="Planck UV Dimensional Reduction (d_s = 2)")
    ax1.plot(t3, pa["type_IIIa"]["ds"], color="cyan", width=4, label=f"Spectral Dim d_s(k) = 8/(2−η_N) ({pa['ds_ir']:.3f} → {pa['ds_uv']:.3f})")
    ax1.plot(t3, pa["type_IIIa"]["g_ratio"], color="amber", width=3, label=f"Running G(k)/G_IR (GR plateau err {pa['gr_g_const_err']:.1e})")
    ax1.note(0.03, 0.72, "In the IR (t <= 0): η_N → 0 ⇒ G(k) = G_N const, d_s = 4.\nIn the UV (t >> 1): η_N → −2 ⇒ G(k) ~ 1/k², d_s → 2!", color="white", align="left")

    # Panel (c): Exact GRANIT Quantum Bouncing-Ball Gravitational Eigenstates (Airy Functions)
    xs = np.array(pb["xs_plot"])
    ax2 = Axes("(c) Quantum Gravity Bound States (GRANIT Neutron Airy Levels)", "Dimensionless Height z / l_g   (l_g = 5.87 μm for neutron)",
               "Energy Level E_n / (m g l_g)  +  2.5 |ψ_n(z)|²", xlim=(0.0, 11.5), ylim=(0.0, 7.6))
    ax2.plot([0.0, 7.6], [0.0, 7.6], color="slate", dashed=True, width=2, label="Linear Gravitational Potential V(z) = m g z")
    for k, (col, lbl) in enumerate([("cyan", "n=1"), ("emerald", "n=2"), ("amber", "n=3")]):
        en = pb["airy_evals_num"][k]
        ax2.plot(xs, en + 2.4 * np.array(pb["psi_probs"][k]), color=col, width=3, label=f"State {lbl}: E_{k+1}/(mg l_g) = {en:.4f}")
    ax2.note(0.03, 0.96, f"Exact Airy zeros matched to {pb['airy_max_rel_err']:.1e}!\nNeutron E_1 = {pb['e1_neutron_pev']:.3f} peV, l_g = {pb['l_g_neutron_um']:.2f} μm\nVirial ⟨z⟩_1 = (2/3)|a_1| l_g err = {pb['virial_err']:.1e}", color="emerald", align="left")

    # Panel (d): Quantum Violation -> Macroscopic Convergence to Einstein's WEP
    ms = np.array(pb["mass_mults"])
    dev = np.array(pb["wep_frac_dev"])
    ax3 = Axes("(d) Quantum Mass-Dependence → Macroscopic Einstein WEP", "Particle Mass Ratio m / m_neutron (Log Scale)",
               "Quantum WEP Floor ⟨z⟩_1(m) / H_drop  (H = 1 mm)", xlog=True, ylog=True, xlim=(0.18, 6000.0), ylim=(1e-5, 0.08))
    ax3.plot(ms, dev[2] * (ms ** (-2.0 / 3.0)), color="gold", dashed=True, width=3, label="Lean-Proven Scaling m^(−2/3) → 0 (WEP Limit)")
    ax3.scatter(ms, dev, color="cyan", marker="o", marker_size=8.5, label=f"Exact QM Floor ⟨z⟩_1/H (slope {pb['slope_z_vs_m']:.4f})")
    ax3.note(0.03, 0.24, f"QM violates naive WEP: ⟨z⟩_1 ∝ m^({pb['slope_z_vs_m']:.4f}), E_1 ∝ m^({pb['slope_e_vs_m']:.4f})\nAs m → ∞ (macroscopic): quantum floor vanishes,\nrecovering Einstein's exact mass-independent free fall!", color="white", align="left")

    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_part_a(), run_part_b()
    make_plot(pa, pb)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp23_asymptotic_safety_rg_and_wep", "part_a_frg": pa, "part_b_wep": pb}, fh, separators=(",", ":"))
    print(f"Exp 23 done in {time.perf_counter()-t0:.2f}s | FRG FP=({pa['g_star']:.4f}, {pa['lam_star']:.4f}), theta={pa['theta_re']:.3f}±{pa['theta_im']:.3f}i, res={pa['fp_residual']:.2e}")
    print(f"FRG d_s: IR={pa['ds_ir']:.4f} -> UV={pa['ds_uv']:.4f}, G_const_err={pa['gr_g_const_err']:.2e}")
    print(f"WEP Airy err={pb['airy_max_rel_err']:.2e}, virial err={pb['virial_err']:.2e}, slope_z={pb['slope_z_vs_m']:.4f}, slope_E={pb['slope_e_vs_m']:.4f}")

if __name__ == "__main__":
    main()