"""Exp 13: Dark Energy from QM Scale-Up — Vacuum Catastrophe, CKN Bound, Non-Local IR Gravity & Holographic Equipartition."""
from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Dict, Tuple
import numpy as np
from scipy.integrate import cumulative_trapezoid, quad, solve_ivp
from scipy.optimize import brentq

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH, DATA_PATH = os.path.join(ROOT, "plots", "exp13_dark_energy_qm_scaleup.png"), os.path.join(ROOT, "results", "exp13_data.json")
OM0, OR0, LLR_BOUND_YR = 0.315, 9.2e-5, 7.1e-14
OL0, H0_SI = 1.0 - OM0 - OR0, 67.4e3 / 3.085677581491367e22
H0_YR, LH0_LP = H0_SI * 31557600.0, 1.0 / (H0_SI * 5.391247e-44)
rlist = lambda a, d=6: [round(float(v), d) for v in a]
e_mat = lambda x: OM0 * np.exp(-3.0 * x) + OR0 * np.exp(-4.0 * x)
de_mat = lambda x: -3.0 * OM0 * np.exp(-3.0 * x) - 4.0 * OR0 * np.exp(-4.0 * x)
rel_cons = lambda dode, ode, w: float(np.max(np.abs(dode + 3.0 * (1.0 + w) * ode) / (np.abs(dode) + 3.0 * np.abs(ode))))

def rho_qft_exact(lam: float, mass: float = 0.0) -> float:
    if mass == 0.0:
        return (lam ** 4) / (16.0 * math.pi ** 2)
    root = math.sqrt(lam ** 2 + mass ** 2)
    return (lam * (2.0 * lam ** 2 + mass ** 2) * root - (mass ** 4) * math.asinh(lam / mass)) / (32.0 * math.pi ** 2)

def run_part_a() -> Dict[str, Any]:
    m_test, l_box = 0.5, 10.0
    quad_errs = [abs(quad(lambda k: (k ** 2) * math.sqrt(k ** 2 + m_test ** 2) / (4.0 * math.pi ** 2), 0.0, lam, epsabs=1e-14, epsrel=1e-13)[0] - rho_qft_exact(lam, m_test)) / rho_qft_exact(lam, m_test) for lam in (1.0, 5.0, 20.0)]
    dk, lams_lat = 2.0 * math.pi / l_box, np.array([3.0, 5.0, 8.0, 12.0, 16.0])
    ns = np.arange(-int(math.ceil(float(lams_lat[-1]) / dk)), int(math.ceil(float(lams_lat[-1]) / dk)) + 1, dtype=np.float64)
    nx, ny, nz = np.meshgrid(ns, ns, ns, indexing="ij")
    kmag = dk * np.sqrt(nx ** 2 + ny ** 2 + nz ** 2).ravel()
    rho_lat = np.array([0.5 * float(np.sum(np.sqrt(kmag[kmag <= lam] ** 2 + m_test ** 2))) / (l_box ** 3) for lam in lams_lat])
    rho_cont = np.array([rho_qft_exact(float(lam), m_test) for lam in lams_lat])
    lams_uv, lh_grid = np.geomspace(1e-2, 1e2, 41), np.geomspace(1e2, 1e61, 120)
    rho_qft_pl, rho_ckn = rho_qft_exact(1.0), 3.0 / (8.0 * math.pi * (lh_grid ** 2))
    rho_qft_ckn = (lh_grid ** -2.0) / (16.0 * math.pi ** 2)
    rho_de_obs, rho_ckn_h0 = 3.0 * OL0 / (8.0 * math.pi * (LH0_LP ** 2)), 3.0 / (8.0 * math.pi * (LH0_LP ** 2))
    rng, eta, rho_vac = np.random.default_rng(13), np.diag([-1.0, 1.0, 1.0, 1.0]), 1e120
    flux_vac, flux_mat, null_errs, tf_errs = [], [], [], []
    for _ in range(200):
        mat = np.eye(4) + 0.35 * rng.standard_normal((4, 4))
        while abs(float(np.linalg.det(mat))) < 0.2:
            mat = np.eye(4) + 0.35 * rng.standard_normal((4, 4))
        g, n_dir = mat.T @ eta @ mat, rng.standard_normal(3)
        n_dir /= float(np.linalg.norm(n_dir))
        k_vec, u_cov = np.linalg.solve(mat, np.concatenate(([1.0], n_dir))), g @ np.linalg.solve(mat, np.array([1.0, 0.0, 0.0, 0.0]))
        t_vac = -rho_vac * g
        null_errs.append(abs(float(k_vec @ g @ k_vec)))
        flux_vac.append(abs(float(k_vec @ t_vac @ k_vec)) / rho_vac)
        flux_mat.append(abs(float(k_vec @ np.outer(u_cov, u_cov) @ k_vec)))
        t_tf = t_vac - 0.25 * float(np.trace(np.linalg.inv(g) @ t_vac)) * g
        tf_errs.append(float(np.linalg.norm(t_tf)) / (rho_vac * float(np.linalg.norm(g))))
    return {
        "lh0_over_lp": LH0_LP, "rho_de_obs_mp4": rho_de_obs, "rho_qft_planck_mp4": rho_qft_pl,
        "overshoot_qft_vs_obs": rho_qft_pl / rho_de_obs, "overshoot_mp4_vs_obs": 1.0 / rho_de_obs,
        "rho_ckn_h0_mp4": rho_ckn_h0, "ckn_over_obs_ratio": rho_ckn_h0 / rho_de_obs,
        "lam_ckn_h0_mev": (LH0_LP ** -0.5) * 1.22089e28 * 1e3, "qft_quad_max_rel_err": float(max(quad_errs)),
        "qft_uv_slope": float(np.polyfit(np.log(lams_uv), np.log([rho_qft_exact(float(v)) for v in lams_uv]), 1)[0]),
        "lattice_uv_slope": float(np.polyfit(np.log(lams_lat), np.log(rho_lat), 1)[0]),
        "lattice_cont_rel_diff_maxlam": float(abs(rho_lat[-1] - rho_cont[-1]) / rho_cont[-1]),
        "ckn_log_slope": float(np.polyfit(np.log(lh_grid), np.log(rho_ckn), 1)[0]),
        "lh_grid": [float(v) for v in lh_grid], "rho_ckn_grid": [float(v) for v in rho_ckn],
        "rho_qft_ckn_grid": [float(v) for v in rho_qft_ckn], "null_cone_trials": 200,
        "max_null_norm_err": float(max(null_errs)), "max_vac_null_flux_norm": float(max(flux_vac)),
        "max_tracefree_vac_err": float(max(tf_errs)), "mean_matter_null_flux": float(np.mean(flux_mat)),
    }

def solve_rr_ode(gamma: float, x_eval: np.ndarray, x_init: float = -14.0) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    def rhs(x: float, y: np.ndarray) -> list[float]:
        u, up, v, vp, ode = float(y[0]), float(y[1]), float(y[2]), float(y[3]), float(y[4])
        h2 = float(e_mat(x)) + ode
        zeta = (float(de_mat(x)) + 3.0 * gamma * u - 12.0 * gamma * h2 * vp + 3.0 * gamma * h2 * up * vp) / (2.0 * h2 * (1.0 - 3.0 * gamma * v))
        return [up, 6.0 * (2.0 + zeta) - (3.0 + zeta) * up, vp, u / h2 - (3.0 + zeta) * vp, gamma * (3.0 * u + 6.0 * zeta * h2 * v - 12.0 * h2 * vp + 3.0 * h2 * up * vp)]
    sol = solve_ivp(rhs, (x_init, float(x_eval[-1])), [0.0] * 5, method="DOP853", t_eval=x_eval, rtol=1e-12, atol=1e-14)
    return sol.y[0], sol.y[1], sol.y[2], sol.y[3], sol.y[4]

def rr_obs(gamma: float, x: np.ndarray, u: np.ndarray, up: np.ndarray, v: np.ndarray, vp: np.ndarray, ode: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    h2 = e_mat(x) + ode
    h2_fr = (e_mat(x) + 0.25 * gamma * u ** 2) / (1.0 - 3.0 * gamma * (v + vp - (1.0 / 6.0) * up * vp))
    y_val = 0.25 * u ** 2 + 3.0 * h2 * (v + vp - (1.0 / 6.0) * up * vp)
    zeta = (de_mat(x) + 3.0 * gamma * u - 12.0 * gamma * h2 * vp + 3.0 * gamma * h2 * up * vp) / (2.0 * h2 * (1.0 - 3.0 * gamma * v))
    yp = 3.0 * u + 6.0 * zeta * h2 * v - 12.0 * h2 * vp + 3.0 * h2 * up * vp
    return h2, h2_fr, yp, -1.0 - yp / (3.0 * y_val)

def run_part_b() -> Dict[str, Any]:
    xs, zs = np.linspace(-7.0, 1.5, 851), np.linspace(0.0, 2.5, 251)
    i0, xz, az, delta_b, nu = int(np.argmin(np.abs(xs))), -np.log(1.0 + zs), 1.0 / (1.0 + zs), 0.08, 0.005
    gamma = float(brentq(lambda g: float(e_mat(0.0)) + float(solve_rr_ode(g, np.array([0.0]))[4][0]) - 1.0, 0.005, 0.015, xtol=1e-13))
    u, up, v, vp, ode_rr = solve_rr_ode(gamma, xs)
    h2_rr, h2_rr_fr, yp_rr, w_rr = rr_obs(gamma, xs, u, up, v, vp, ode_rr)
    rr_fr_err, rr_cons_err = float(np.max(np.abs(h2_rr - h2_rr_fr) / h2_rr)), rel_cons(gamma * yp_rr, ode_rr, w_rr)
    dg_g_h0 = float(3.0 * gamma * vp[i0] / (1.0 - 3.0 * gamma * v[i0]))
    dg_g_yr, h2_lcdm = H0_YR * dg_g_h0, e_mat(xs) + OL0
    z_lcdm, z_bar = de_mat(xs) / (2.0 * h2_lcdm), de_mat(xs) / ((2.0 - delta_b) * (e_mat(xs) + OL0))
    sol_b = solve_ivp(lambda x, y: [float(de_mat(x)) / ((2.0 - delta_b) * (float(e_mat(x)) + OL0))], (-7.0, 1.5), [math.log(float(e_mat(-7.0)) + OL0) / (2.0 - delta_b)], method="DOP853", t_eval=xs, rtol=1e-12, atol=1e-14)
    h_bar_ex = (e_mat(xs) + OL0) ** (1.0 / (2.0 - delta_b))
    bar_ode_err, h2_bar = float(np.max(np.abs(np.exp(sol_b.y[0]) - h_bar_ex) / h_bar_ex)), h_bar_ex ** 2
    ode_bar, dode_bar = h2_bar - e_mat(xs), ((2.0 / (2.0 - delta_b)) * (e_mat(xs) + OL0) ** (delta_b / (2.0 - delta_b)) - 1.0) * de_mat(xs)
    bar_cons_err = rel_cons(dode_bar, ode_bar, -1.0 - dode_bar / (3.0 * ode_bar))
    sol_r = solve_ivp(lambda x, y: [float(de_mat(x)) / (2.0 * (float(e_mat(x)) + OL0 - nu))], (-7.0, 1.5), [0.5 * math.log((float(e_mat(-7.0)) + OL0 - nu) / (1.0 - nu))], method="DOP853", t_eval=xs, rtol=1e-12, atol=1e-14)
    h2_rvm = (e_mat(xs) + OL0 - nu) / (1.0 - nu)
    rvm_ode_err = float(np.max(np.abs(np.exp(sol_r.y[0]) - np.sqrt(h2_rvm)) / np.sqrt(h2_rvm)))
    ode_rvm, dode_rvm = h2_rvm - e_mat(xs), (nu / (1.0 - nu)) * de_mat(xs)
    rvm_cons_err = rel_cons(dode_rvm, ode_rvm, -1.0 - dode_rvm / (3.0 * ode_rvm))
    uz, upz, vz, vpz, odez = (arr[::-1] for arr in solve_rr_ode(gamma, xz[::-1]))
    h2z_rr, _, _, wz_rr = rr_obs(gamma, xz, uz, upz, vz, vpz, odez)
    h2z_l, h2z_b, h2z_r = e_mat(xz) + OL0, (e_mat(xz) + OL0) ** (2.0 / (2.0 - delta_b)), (e_mat(xz) + OL0 - nu) / (1.0 - nu)
    wz_b = -1.0 - (((2.0 / (2.0 - delta_b)) * (e_mat(xz) + OL0) ** (delta_b / (2.0 - delta_b)) - 1.0) * de_mat(xz)) / (3.0 * (h2z_b - e_mat(xz)))
    wz_r = -1.0 - ((nu / (1.0 - nu)) * de_mat(xz)) / (3.0 * (h2z_r - e_mat(xz)))
    dl_fn = lambda h: (1.0 + zs) * cumulative_trapezoid(1.0 / h, zs, initial=0.0)
    dl_l = dl_fn(np.sqrt(h2z_l))
    ddl = lambda h2: np.where(zs > 0.0, 100.0 * (dl_fn(np.sqrt(h2)) - dl_l) / np.where(zs > 0.0, dl_l, 1.0), 0.0)
    ddl_rr, ddl_b, ddl_r = ddl(h2z_rr), ddl(h2z_b), ddl(h2z_r)
    cpl, pm = lambda wz: [float(v) for v in np.polyfit(1.0 - az[zs <= 1.0], wz[zs <= 1.0], 1)[::-1]], xs >= -2.2
    return {
        "rr_gamma": gamma, "rr_m_over_h0": 3.0 * math.sqrt(gamma), "rr_h0": float(math.sqrt(h2_rr[i0])),
        "rr_max_rel_friedmann_err": rr_fr_err, "rr_max_cons_err": rr_cons_err, "barrow_delta": delta_b,
        "barrow_ode_err": bar_ode_err, "barrow_cons_err": bar_cons_err, "rvm_nu": nu, "rvm_ode_err": rvm_ode_err,
        "rvm_cons_err": rvm_cons_err, "max_residual_all": max(rr_fr_err, rr_cons_err, bar_ode_err, bar_cons_err, rvm_ode_err, rvm_cons_err),
        "padmanabhan_diseq_lcdm_z0": float(-z_lcdm[i0]), "padmanabhan_diseq_lcdm_x15": float(-z_lcdm[-1]),
        "padmanabhan_diseq_barrow_x15": float(-z_bar[-1]), "rr_3gV0": float(3.0 * gamma * v[i0]),
        "rr_dG_G_over_H0": dg_g_h0, "rr_dG_G_yr": dg_g_yr, "llr_bound_yr": LLR_BOUND_YR,
        "rr_llr_violation_factor": abs(dg_g_yr) / LLR_BOUND_YR,
        "cpl_z0_1": {"rr": cpl(wz_rr), "barrow": cpl(wz_b), "rvm": cpl(wz_r)},
        "w_z0": {"lcdm": -1.0, "rr": float(wz_rr[0]), "barrow": float(wz_b[0]), "rvm": float(wz_r[0])},
        "w_z25": {"lcdm": -1.0, "rr": float(wz_rr[-1]), "barrow": float(wz_b[-1]), "rvm": float(wz_r[-1])},
        "ddl_pct_z1": {"rr": float(ddl_rr[100]), "barrow": float(ddl_b[100]), "rvm": float(ddl_r[100])},
        "ddl_pct_z25": {"rr": float(ddl_rr[-1]), "barrow": float(ddl_b[-1]), "rvm": float(ddl_r[-1])},
        "x_plot": rlist(xs[pm], 4), "adot_lcdm": rlist((np.exp(xs) * np.sqrt(h2_lcdm))[pm], 5),
        "adot_rr": rlist((np.exp(xs) * np.sqrt(h2_rr))[pm], 5), "adot_bar": rlist((np.exp(xs) * np.sqrt(h2_bar))[pm], 5),
        "diseq_lcdm": rlist((-z_lcdm)[pm], 5), "diseq_bar": rlist((-z_bar)[pm], 5), "z_grid": rlist(zs, 4),
        "wz_rr": rlist(wz_rr, 5), "wz_bar": rlist(wz_b, 5), "wz_rvm": rlist(wz_r, 5),
        "ddl_rr": rlist(ddl_rr, 5), "ddl_bar": rlist(ddl_b, 5), "ddl_rvm": rlist(ddl_r, 5),
    }

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1680, height=1180, suptitle="Exp 13: Dark Energy from QM Scale-Up — Vacuum Catastrophe, Non-Local IR Gravity & Holographic Equipartition", subtitle="Cohen-Kaplan-Nelson UV-IR Bound, Jacobson Null-Cone Decoupling, Maggiore R□⁻²R (Λ=0), Barrow Fractal Horizon & Running Vacuum")
    lh, xp, zg = np.array(pa["lh_grid"]), np.array(pb["x_plot"]), np.array(pb["z_grid"])
    ax0 = Axes("(a) 10¹²² QFT Vacuum Catastrophe vs CKN Holographic Bound", "Horizon Scale L_H / ℓ_P", "Vacuum Energy Density ρ / M_P⁴", xlog=True, ylog=True, xlim=(1e2, 4e61), ylim=(1e-128, 1e6))
    ax0.legend_loc = "lower left"; ax0.axvline(pa["lh0_over_lp"], color="gold", dashed=True)
    for y, c, w, d, lb in [(np.full_like(lh, 1.0), "slate", 2, True, "Planck Scale M_P⁴"), (np.full_like(lh, pa["rho_qft_planck_mp4"]), "coral", 4, False, "Naive 3D QFT (Λ_UV = M_P): ∝ Λ⁴"), (pa["rho_ckn_grid"], "cyan", 4, False, "CKN Bound ρ_CKN = 3M_P²/(8πL_H²)"), (pa["rho_qft_ckn_grid"], "emerald", 3, True, "QFT at Λ_CKN = (M_P/L_H)½")]:
        ax0.plot(lh, y, color=c, width=w, dashed=d, label=lb)
    ax0.scatter([pa["lh0_over_lp"]], [pa["rho_de_obs_mp4"]], color="gold", marker="D", marker_size=9.5, label="Observed ρ_DE (H₀, Ω_Λ=0.685)")
    ax0.note(0.97, 0.77, f"Naive QFT/obs = {pa['overshoot_qft_vs_obs']:.1e} (M_P⁴: {pa['overshoot_mp4_vs_obs']:.1e})\nCKN slope = {pa['ckn_log_slope']:.3f} → ρ_CKN/ρ_obs = {pa['ckn_over_obs_ratio']:.2f}\n3D lattice slope = {pa['lattice_uv_slope']:.2f} (exact 4.00)", color="white", align="right")
    ax1 = Axes("(b) Emergent Acceleration H/(1+z) & Padmanabhan Equipartition", "Cosmological e-fold x = ln(a)", "ȧ / H₀ = H/(1+z)  &  (N_sur − N_bulk)/N_sur", xlim=(-2.2, 1.5), ylim=(-0.2, 4.4))
    ax1.legend_loc = "upper left"; ax1.axhline(0.0, color="slate", dashed=True); ax1.axvline(0.0, color="gold", dashed=True)
    for k, c, w, d, lb in [("adot_lcdm", "white", 3, True, "ΛCDM ȧ/H₀ (GR + bare Λ)"), ("adot_rr", "coral", 4, False, "Maggiore R□⁻²R ȧ/H₀ (Λ=0)"), ("adot_bar", "cyan", 3, False, "Barrow Fractal ȧ/H₀ (Δ=0.08)"), ("diseq_lcdm", "emerald", 4, False, "(N_sur−N_bulk)/N_sur (Δ=0)"), ("diseq_bar", "violet", 3, True, "(N_sur−N_bulk)/N_sur (Δ=0.08)")]:
        ax1.plot(xp, pb[k], color=c, width=w, dashed=d, label=lb)
    ax1.note(0.97, 0.24, f"Future x=+1.5: ΔN/N → {pb['padmanabhan_diseq_lcdm_x15']:.4f} (dS)\nTurnaround d²a/dt²=0 at ΔN/N=1 (z≈0.63)\nRR m/H₀={pb['rr_m_over_h0']:.3f} (strict Λ=0)", color="emerald", align="right")
    ax2 = Axes("(c) Evolving Dark Energy Equation of State w_eff(z)", "Redshift z", "Effective Equation of State w_eff(z)", xlim=(0.0, 2.5), ylim=(-1.28, 0.05))
    ax2.legend_loc = "upper left"; ax2.axhline(-1.0, color="white", dashed=True, label="Einstein ΛCDM / Barrow Δ=0 (w=−1)")
    for k, c, lb in [("wz_rr", "coral", f"Maggiore R□⁻²R (w₀={pb['w_z0']['rr']:.3f})"), ("wz_bar", "cyan", f"Barrow Δ=0.08 (w₀={pb['w_z0']['barrow']:.3f})"), ("wz_rvm", "amber", f"Running Vacuum ν=0.005 (w₀={pb['w_z0']['rvm']:.3f})")]:
        ax2.plot(zg, pb[k], color=c, width=4, label=lb)
    c_rr, c_b, c_r = pb["cpl_z0_1"]["rr"], pb["cpl_z0_1"]["barrow"], pb["cpl_z0_1"]["rvm"]
    ax2.note(0.97, 0.54, f"CPL fit (z≤1): RR ({c_rr[0]:.3f}, {c_rr[1]:+.3f})\nBarrow ({c_b[0]:.3f}, {c_b[1]:+.3f}) | RVM ({c_r[0]:.3f}, {c_r[1]:+.3f})\nMax ODE/cons resid ≤ {pb['max_residual_all']:.1e}", color="white", align="right")
    ax3 = Axes("(d) Luminosity Distance Δd_L/d_L & LLR / Unimodular Audit", "Redshift z", "Δd_L / d_L^(ΛCDM) (%)", xlim=(0.0, 2.5), ylim=(-3.7, 4.4))
    ax3.legend_loc = "lower left"; ax3.fill_between(zg, np.full_like(zg, -1.0), np.full_like(zg, 1.0), color="emerald", alpha=38); ax3.axhline(0.0, color="white", dashed=True)
    for k, c, lb in [("ddl_rr", "coral", f"Maggiore R□⁻²R (+{pb['ddl_pct_z1']['rr']:.2f}% at z=1)"), ("ddl_bar", "cyan", f"Barrow Δ=0.08 ({pb['ddl_pct_z25']['barrow']:.2f}% at z=2.5)"), ("ddl_rvm", "amber", f"Running Vacuum ({pb['ddl_pct_z25']['rvm']:.2f}% at z=2.5)")]:
        ax3.plot(zg, pb[k], color=c, width=4, label=lb)
    ax3.note(0.03, 0.96, f"LLR bound: |Ġ/G| < 7.1e-14 yr⁻¹\nRR Ġ_eff/G = +{pb['rr_dG_G_yr']:.2e} yr⁻¹ ({pb['rr_llr_violation_factor']:.0f}× FAIL!)\nNull-cone |T_vac k k|/ρ ≤ {pa['max_vac_null_flux_norm']:.1e} (200 g_μν)\nShaded: ±1% SN/BAO precision band", color="amber", align="left")
    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_part_a(), run_part_b()
    make_plot(pa, pb)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp13_dark_energy_qm_scaleup", "part_a": pa, "part_b": pb}, fh, separators=(",", ":"))
    print(f"Exp 13 done in {time.perf_counter()-t0:.2f}s | QFT/obs={pa['overshoot_qft_vs_obs']:.2e} | CKN slope={pa['ckn_log_slope']:.4f} ratio={pa['ckn_over_obs_ratio']:.3f} | null_flux<={pa['max_vac_null_flux_norm']:.2e}")
    print(f"RR: gamma={pb['rr_gamma']:.6f} m/H0={pb['rr_m_over_h0']:.4f} h(0)={pb['rr_h0']:.12f} fr_err={pb['rr_max_rel_friedmann_err']:.2e} cons_err={pb['rr_max_cons_err']:.2e} dG/G={pb['rr_dG_G_yr']:.2e}/yr ({pb['rr_llr_violation_factor']:.1f}x LLR)")
    print(f"Barrow(0.08): ode_err={pb['barrow_ode_err']:.2e} cons_err={pb['barrow_cons_err']:.2e} | RVM(0.005): ode_err={pb['rvm_ode_err']:.2e} cons_err={pb['rvm_cons_err']:.2e} | max_all={pb['max_residual_all']:.2e}")

if __name__ == "__main__":
    main()
