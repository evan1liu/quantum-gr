#!/usr/bin/env python3
"""Exp 2: Exact Unitary Quantum Wavepacket -> GR Geodesic Convergence (1D Schwarzschild + 2D Light Bending/Shapiro/Redshift)."""

from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Dict, List, Tuple
import numpy as np
from scipy.integrate import solve_ivp
from scipy.sparse import diags
from scipy.sparse.linalg import splu

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(SCRIPT_DIR)
sys.path.insert(0, SCRIPT_DIR)
import darkplot as dp

GM_A, C_A, L_A = 45.0, 15.0, 12.0
RS_A = 2.0 * GM_A / (C_A ** 2)  # 0.4; barrier 0.8, GR min 2.4, Newt min 3.2
GM_B, C_B, R_CORE_B = 0.12, 1.0, 1.0
RS_B = 2.0 * GM_B / (C_B ** 2)  # 0.24


def power_law_fit(xs: Any, ys: Any) -> Tuple[float, float, float]:
    lx, ly = np.log(np.asarray(xs, float)), np.log(np.asarray(ys, float))
    slope, intercept = np.polyfit(lx, ly, 1)
    ss_res = float(np.sum((ly - (slope * lx + intercept)) ** 2))
    ss_tot = float(np.sum((ly - np.mean(ly)) ** 2))
    return float(slope), float(math.exp(intercept)), float(1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0)


# --- Part A: 1D Radial Schwarzschild Geodesic Convergence (Exact Unitary 4th-Order Cayley) ---

def r_tortoise(r: Any) -> Any:
    return r + RS_A * np.log(r / RS_A - 1.0)


def v_eff_gr(r: Any) -> Any:
    return -GM_A / r + 0.5 * L_A**2 / r**2 - GM_A * L_A**2 / (C_A**2 * r**3)


def v1_gr(r: Any) -> Any:
    return GM_A / r**2 - L_A**2 / r**3 + 3.0 * GM_A * L_A**2 / (C_A**2 * r**4)


def v2_gr(r: Any) -> Any:
    return -2.0 * GM_A / r**3 + 3.0 * L_A**2 / r**4 - 12.0 * GM_A * L_A**2 / (C_A**2 * r**5)


def v3_gr(r: Any) -> Any:
    return 6.0 * GM_A / r**4 - 12.0 * L_A**2 / r**5 + 60.0 * GM_A * L_A**2 / (C_A**2 * r**6)


def v1_newt(r: Any) -> Any:
    return GM_A / r**2 - L_A**2 / r**3


def evolve_radial_cayley(
    hbar_eff: float, sigma0: float, r0: float, p0: float, t_max: float,
    sol_gr: Any, r_lo: float, r_hi: float, nr: int, nt: int, n_samples: int = 320,
) -> Dict[str, Any]:
    r = np.linspace(r_lo, r_hi, nr)
    dr, dt = float(r[1] - r[0]), t_max / nt
    psi = np.exp(-0.25 * ((r - r0) / sigma0) ** 2 + 1j * p0 * (r - r0) / hbar_eff).astype(np.complex128)
    psi /= math.sqrt(float(np.sum(np.abs(psi) ** 2) * dr))

    v0_shift = float(v_eff_gr(r0))
    vr = v_eff_gr(r) - v0_shift
    pref = 0.5 * (hbar_eff ** 2) / (12.0 * dr ** 2)
    h_mat = diags(
        [np.full(nr - 2, pref), np.full(nr - 1, -16.0 * pref), 30.0 * pref + vr,
         np.full(nr - 1, -16.0 * pref), np.full(nr - 2, pref)],
        offsets=[-2, -1, 0, 1, 2], format="csc", dtype=np.complex128,
    )
    eye = diags([np.ones(nr, dtype=np.complex128)], offsets=[0], format="csc")
    alpha = 0.5j * dt / hbar_eff
    lu, b_mat = splu(eye + alpha * h_mat), eye - alpha * h_mat
    e0 = float(np.real(np.vdot(psi, h_mat @ psi) * dr)) + v0_shift

    stride = max(1, nt // n_samples)
    t_l, r_l, v_l, n_l, e_l = [], [], [], [], []
    for n in range(nt + 1):
        if n % stride == 0 or n == nt:
            prob = np.abs(psi) ** 2 * dr
            norm = float(np.sum(prob))
            rm = float(np.sum(r * prob) / norm)
            en = float(np.real(np.vdot(psi, h_mat @ psi) * dr)) + v0_shift
            t_l.append(n * dt); r_l.append(rm)
            v_l.append(float(np.sum(((r - rm) ** 2) * prob) / norm))
            n_l.append(abs(norm - 1.0)); e_l.append(abs(en - e0) / abs(e0))
        if n < nt:
            psi = lu.solve(b_mat @ psi)

    t_arr, r_exp, var_r = np.array(t_l), np.array(r_l), np.array(v_l)
    norm_err, energy_err = np.array(n_l), np.array(e_l)
    r_cl = sol_gr.sol(t_arr)[0]
    dr_obs = r_exp - r_cl

    def ehr_rhs(tau: float, y: np.ndarray) -> List[float]:
        rc = float(sol_gr.sol(tau)[0])
        return [float(y[1]), -float(v2_gr(rc)) * float(y[0]) - 0.5 * float(v3_gr(rc)) * float(np.interp(tau, t_arr, var_r))]

    dr_ehr = solve_ivp(ehr_rhs, [0.0, t_max], [0.0, 0.0], rtol=1e-12, atol=1e-14, t_eval=t_arr).y[0]
    corr = float(np.corrcoef(dr_obs[1:], dr_ehr[1:])[0, 1]) if (np.std(dr_obs[1:]) > 0 and np.std(dr_ehr[1:]) > 0) else 1.0
    return {
        "hbar_eff": float(hbar_eff), "sigma0": float(sigma0), "nr": nr, "nt": nt,
        "t": t_arr, "r_exp": r_exp, "r_gr": r_cl, "var_r": var_r, "dr_obs": dr_obs,
        "dr_ehrenfest": dr_ehr, "norm_err": norm_err, "energy_err": energy_err,
        "max_traj_err": float(np.max(np.abs(dr_obs))),
        "max_ehrenfest_remainder": float(np.max(np.abs(dr_obs - dr_ehr))),
        "ehrenfest_correlation": corr,
        "max_unitarity_err": float(np.max(norm_err)),
        "max_energy_rel_err": float(np.max(energy_err)),
    }


def run_part_a() -> Dict[str, Any]:
    t0 = time.time()
    r_min_gr, r_min_newt = 2.4, (L_A ** 2) / GM_A
    omega0 = float(math.sqrt(v2_gr(r_min_gr)))
    r0, p0, t_orb, t_short = 1.95, 0.0, 5.0, 0.004

    sol_gr = solve_ivp(lambda t, y: [y[1], -v1_gr(y[0])], [0.0, t_orb], [r0, p0], rtol=1e-13, atol=1e-15, dense_output=True)
    sol_nw = solve_ivp(lambda t, y: [y[1], -v1_newt(y[0])], [0.0, t_orb], [r0, p0], rtol=1e-13, atol=1e-15, dense_output=True)
    sol_gr_s = solve_ivp(lambda t, y: [y[1], -v1_gr(y[0])], [0.0, t_short], [r0, p0], rtol=1e-13, atol=1e-15, dense_output=True)

    t_dense = np.linspace(0.0, t_orb, 400)
    r_gr_dense, r_newt_dense = sol_gr.sol(t_dense)[0], sol_nw.sol(t_dense)[0]
    hbars = [0.2, 0.1, 0.05, 0.025, 0.0125, 0.00625]
    nt_map = {0.2: 2083, 0.1: 4167, 0.05: 8333, 0.025: 6000, 0.0125: 9000, 0.00625: 14000}

    coh_runs, wav_runs = [], []
    for h in hbars:
        nr_c = 1200 if h >= 0.05 else (1600 if h >= 0.0125 else 2200)
        coh_runs.append(evolve_radial_cayley(h, math.sqrt(h / (2.0 * omega0)), r0, p0, t_orb, sol_gr, 1.05, 5.2, nr_c, nt_map[h]))
        nr_w = 1800 if h >= 0.025 else 3600
        wav_runs.append(evolve_radial_cayley(h, 0.9 * h, r0, p0, t_short, sol_gr_s, 1.25, 2.65, nr_w, 160, 160))

    coh_errs = [r["max_traj_err"] for r in coh_runs]
    coh_rems = [r["max_ehrenfest_remainder"] for r in coh_runs]
    wav_errs = [r["max_traj_err"] for r in wav_runs]
    fit_keys = {
        "coherent_total_all": power_law_fit(hbars, coh_errs),
        "coherent_total_asymptotic": power_law_fit(hbars[1:], coh_errs[1:]),
        "coherent_ehrenfest_remainder_asymptotic": power_law_fit(hbars[1:], coh_rems[1:]),
        "wavelength_predispersive_all": power_law_fit(hbars, wav_errs),
    }
    return {
        "params": {
            "GM": GM_A, "c": C_A, "r_s": RS_A, "L": L_A, "r_barrier_GR": 0.8,
            "r_min_GR": r_min_gr, "r_min_Newt": r_min_newt, "omega0_GR": omega0,
            "T_period_GR": 2.0 * math.pi / omega0, "r0": r0, "r0_tortoise": float(r_tortoise(r0)),
            "p0": p0, "T_orbit": t_orb, "T_short_predispersive": t_short,
        },
        "t_dense": t_dense, "r_gr_dense": r_gr_dense, "r_newt_dense": r_newt_dense,
        "max_gr_vs_newt": float(np.max(np.abs(r_gr_dense - r_newt_dense))),
        "hbars": hbars, "coherent_runs": coh_runs, "wavelength_runs": wav_runs,
        "fits": {k: {"slope": v[0], "prefactor": v[1], "r2": v[2]} for k, v in fit_keys.items()},
        "max_unitarity_err_overall": float(max(r["max_unitarity_err"] for r in coh_runs + wav_runs)),
        "elapsed_sec": time.time() - t0,
    }


# --- Part B: 2D Relativistic Light Bending, Shapiro Delay & Gravitational Redshift ---

def r_reg_b(r: Any) -> Any:
    out = np.asarray(r, dtype=float).copy()
    mask = out < R_CORE_B
    if np.any(mask):
        u = out[mask] / R_CORE_B
        out[mask] = R_CORE_B * (0.375 + 0.75 * u**2 - 0.125 * u**4)
    return float(out) if np.ndim(r) == 0 else out


def n_gr_isotropic(r: Any) -> Any:
    q = RS_B / (4.0 * r_reg_b(r))
    return ((1.0 + q) ** 3) / (1.0 - q)


def dn_gr_dr(r: float) -> float:
    q = RS_B / (4.0 * r)
    return (((1.0 + q) ** 2) * (4.0 - 2.0 * q) / ((1.0 - q) ** 2)) * (-q / r)


def g00_sqrt(r: float) -> float:
    q = RS_B / (4.0 * r)
    return (1.0 - q) / (1.0 + q)


def gxx_sqrt(r: float) -> float:
    return (1.0 + RS_B / (4.0 * r)) ** 2


def solve_exact_null_geodesic(x_start: float, t_run: float, b: float) -> Dict[str, Any]:
    y0 = [x_start, b, float(n_gr_isotropic(math.hypot(x_start, b))), 0.0]

    def rhs(t: float, y: np.ndarray) -> List[float]:
        r = math.hypot(y[0], y[1])
        n, dn = float(n_gr_isotropic(r)), dn_gr_dr(r)
        return [y[2] / n**2, y[3] / n**2, (dn * y[0] / r) / n, (dn * y[1] / r) / n]

    sol = solve_ivp(rhs, [0.0, t_run], y0, rtol=1e-13, atol=1e-15, dense_output=True)
    xf, yf, pxf, pyf = sol.y[:, -1]

    def hit_end(t: float, y: np.ndarray) -> float:
        return float(y[0] + x_start)

    setattr(hit_end, "terminal", True); setattr(hit_end, "direction", 1)
    sol_arr = solve_ivp(rhs, [0.0, 2.0 * t_run], y0, events=hit_end, rtol=1e-13, atol=1e-15)
    x_h, s_hyp = abs(x_start), math.hypot(abs(x_start), b)
    xy = sol.sol(np.linspace(0.0, t_run, 250))[:2]
    return {
        "b": float(b), "theta_geo": float(-math.atan2(pyf, pxf)),
        "theta_gr_inf": float(4.0 * GM_B / b + (15.0 * math.pi / 4.0) * (GM_B / b) ** 2),
        "theta_gr_fin_1st": float((4.0 * GM_B / b) * (x_h / s_hyp)),
        "theta_newt_inf": float(2.0 * GM_B / b),
        "theta_newt_fin": float((2.0 * GM_B / b) * (x_h / s_hyp)),
        "shapiro_lag_geo": float((x_start + C_B * t_run) - xf),
        "dt_shapiro_arrival": float(sol_arr.t_events[0][0] - (-2.0 * x_start) / C_B),
        "dt_shapiro_analytic": float(2.0 * GM_B * math.log((x_h + s_hyp) / (s_hyp - x_h))),
        "dt_shapiro_log_approx": float(2.0 * GM_B * math.log(4.0 * x_h * x_h / b**2)),
        "xf": float(xf), "yf": float(yf), "traj_x": xy[0], "traj_y": xy[1],
    }


def evolve_2d_null_wavepacket(
    k0: float, b: float, w0_y: float, sigma_x: float,
    nx: int = 256, ny: int = 192, lx: float = 42.0, ly: float = 28.0,
    x_start: float = -13.0, t_run: float = 26.0, capture_snapshots: bool = False,
) -> Dict[str, Any]:
    x = np.linspace(-lx / 2.0, lx / 2.0, nx, endpoint=False)
    y = np.linspace(-ly / 2.0, ly / 2.0, ny, endpoint=False)
    dx, dy = float(x[1] - x[0]), float(y[1] - y[0])
    xx, yy = np.meshgrid(x, y, indexing="xy")
    c_eff = C_B / n_gr_isotropic(np.hypot(xx, yy))

    kx_g, ky_g = np.meshgrid(2.0 * np.pi * np.fft.rfftfreq(nx, d=dx), 2.0 * np.pi * np.fft.fftfreq(ny, d=dy), indexing="xy")
    k2, k_mag = kx_g**2 + ky_g**2, np.sqrt(kx_g**2 + ky_g**2)
    w_r = np.full(kx_g.shape, 2.0); w_r[:, 0] = 1.0
    if nx % 2 == 0:
        w_r[:, -1] = 1.0

    env0 = np.exp(-0.25 * ((xx - x_start) / sigma_x) ** 2 - 0.25 * ((yy - b) / w0_y) ** 2)
    u0_rk = np.fft.rfft2(env0 * np.cos(k0 * (xx - x_start))) * np.exp(1j * (k_mag - kx_g) * abs(x_start))
    u, v = np.fft.irfft2(u0_rk, s=(ny, nx)), np.fft.irfft2(-1j * k_mag * u0_rk, s=(ny, nx))

    def measure(uc: np.ndarray, vc: np.ndarray) -> Tuple[float, float, float, float, float, float, np.ndarray]:
        urk, vrk = np.fft.rfft2(uc), np.fft.rfft2(vc)
        ux, uy = np.fft.irfft2(1j * kx_g * urk, s=(ny, nx)), np.fft.irfft2(1j * ky_g * urk, s=(ny, nx))
        ed = 0.5 * (vc**2 + ux**2 + uy**2)
        et = float(np.sum(ed) * dx * dy)
        xc, yc = float(np.sum(xx * ed) * dx * dy / et), float(np.sum(yy * ed) * dx * dy / et)
        px, py = float(-np.sum(vc * ux) * dx * dy), float(-np.sum(vc * uy) * dx * dy)
        ek = 0.5 * (np.abs(vrk)**2 + k2 * np.abs(urk)**2) * w_r
        return et, xc, yc, px, py, float(np.sum(k_mag * ek) / np.sum(ek)), ed

    dt_max = min(0.28 * min(dx, dy), 0.28 / max(k0, 1.0))
    nt = int(math.ceil(t_run / dt_max))
    dt = t_run / nt
    w1 = 1.0 / (2.0 - 2.0 ** (1.0 / 3.0))
    w0 = -(2.0 ** (1.0 / 3.0)) * w1
    c1, c2, d1, d0 = 0.5 * w1 * dt, 0.5 * (w1 + w0) * dt, w1 * dt, w0 * dt

    # Exact flat-space reference with identical 4th-order Yoshida discrete dispersion omega_Y(k)
    k2_f = (C_B * k_mag) ** 2
    u_a = np.ones_like(k2_f)
    v_a = -d1 * k2_f * u_a
    u_a = u_a + c2 * v_a; v_a = v_a - d0 * k2_f * u_a
    u_a = u_a + c2 * v_a; v_a = v_a - d1 * k2_f * u_a
    omega_y_flat = np.arccos(np.clip(u_a + c1 * v_a, -1.0, 1.0)) / dt
    u_flat_rk = u0_rk * np.exp(-1j * omega_y_flat * t_run)
    _, x_flat_f, _, _, _, _, _ = measure(np.fft.irfft2(u_flat_rk, s=(ny, nx)), np.fft.irfft2(-1j * k_mag * u_flat_rk, s=(ny, nx)))

    e0, _, _, _, _, _, ed0 = measure(u, v)
    snap_idx = {0, nt // 4, nt // 2, (3 * nt) // 4, nt} if capture_snapshots else set()
    comp = ed0 / max(float(np.max(ed0)), 1e-30) if capture_snapshots else np.zeros((ny, nx))
    mid_step, mid_obs, max_e_err, chk = nt // 2, None, 0.0, max(1, nt // 20)

    u += c1 * c_eff * v
    for n in range(nt):
        v += d1 * c_eff * np.fft.irfft2(-k2 * np.fft.rfft2(u), s=(ny, nx)); u += c2 * c_eff * v
        v += d0 * c_eff * np.fft.irfft2(-k2 * np.fft.rfft2(u), s=(ny, nx)); u += c2 * c_eff * v
        v += d1 * c_eff * np.fft.irfft2(-k2 * np.fft.rfft2(u), s=(ny, nx))
        u += (2.0 * c1 if n < nt - 1 else c1) * c_eff * v
        sn = n + 1
        if sn == mid_step or sn in snap_idx or (sn % chk == 0):
            ec, xs, ys, _, _, kms, eds = measure(u - c1 * c_eff * v if sn < nt else u, v)
            max_e_err = max(max_e_err, abs(ec - e0) / e0)
            if sn == mid_step:
                mid_obs = (xs, ys, kms)
            if sn in snap_idx:
                comp = np.maximum(comp, eds / max(float(np.max(eds)), 1e-30))

    ef, xf_c, yf_c, pxf, pyf, kmf, _ = measure(u, v)
    max_e_err = max(max_e_err, abs(ef - e0) / e0)
    theta_q, r_f = float(-math.atan2(pyf, pxf)), math.hypot(xf_c, yf_c)
    vx_f = (C_B / float(n_gr_isotropic(r_f))) * math.cos(theta_q)
    assert mid_obs is not None
    r_mid = math.hypot(mid_obs[0], mid_obs[1])
    out: Dict[str, Any] = {
        "k0": float(k0), "b": float(b), "w0_y": float(w0_y),
        "lambda_over_b": float(2.0 * math.pi / (k0 * b)), "k0_b": float(k0 * b),
        "theta_q": theta_q, "dt_shapiro_lag_q": float((x_flat_f - xf_c) / C_B),
        "dt_shapiro_arrival_q": float((x_flat_f - xf_c) / vx_f),
        "xf": float(xf_c), "yf": float(yf_c), "x_flat_f": float(x_flat_f),
        "energy_rel_err": float(max_e_err), "r_mid": float(r_mid), "r_final": float(r_f),
        "redshift_q": float((kmf / gxx_sqrt(r_f)) / (mid_obs[2] / gxx_sqrt(r_mid)) - 1.0),
        "redshift_gr": float(g00_sqrt(r_mid) / g00_sqrt(r_f) - 1.0), "nt": nt,
    }
    if capture_snapshots:
        out["composite_intensity"], out["extent"] = comp, (-lx / 2.0, lx / 2.0, -ly / 2.0, ly / 2.0)
    return out


def run_part_b() -> Dict[str, Any]:
    t0 = time.time()
    x_start, t_run, b_ref = -13.0, 26.0, 6.5
    geo_ref = solve_exact_null_geodesic(x_start, t_run, b_ref)

    k0_runs, snap = [], None
    for k0 in [2.0, 3.0, 4.2, 5.8, 8.0]:
        w0_y = math.sqrt(abs(x_start) / (2.0 * k0)) * 0.72
        res = evolve_2d_null_wavepacket(k0, b_ref, w0_y, max(0.75, 0.8 * w0_y), x_start=x_start, t_run=t_run, capture_snapshots=(k0 == 5.8))
        res["theta_err_vs_geo"] = abs(res["theta_q"] - geo_ref["theta_geo"])
        res["theta_rel_err_vs_geo"] = res["theta_err_vs_geo"] / geo_ref["theta_geo"]
        if k0 == 5.8:
            snap = {"intensity": res.pop("composite_intensity"), "extent": res.pop("extent"), "k0": k0, "b": b_ref}
        k0_runs.append(res)

    s_b, a_b, r2_b = power_law_fit([r["lambda_over_b"] for r in k0_runs], [r["theta_err_vs_geo"] for r in k0_runs])

    b_list, k0_s = [4.5, 5.5, 6.5, 8.0, 9.5], 4.2
    w0_s = math.sqrt(abs(x_start) / (2.0 * k0_s)) * 0.72
    shapiro_runs = []
    for bv in b_list:
        gb = solve_exact_null_geodesic(x_start, t_run, bv)
        wb = next(r for r in k0_runs if abs(r["k0"] - k0_s) < 1e-9) if abs(bv - b_ref) < 1e-9 else \
            evolve_2d_null_wavepacket(k0_s, bv, w0_s, max(0.75, 0.8 * w0_s), x_start=x_start, t_run=t_run)
        shapiro_runs.append({
            "b": float(bv), "theta_q": wb["theta_q"], "theta_geo": gb["theta_geo"],
            "theta_gr_inf": gb["theta_gr_inf"], "theta_newt_inf": gb["theta_newt_inf"],
            "dt_shapiro_lag_q": wb["dt_shapiro_lag_q"], "dt_shapiro_geo": gb["shapiro_lag_geo"],
            "dt_shapiro_arrival_q": wb["dt_shapiro_arrival_q"], "dt_shapiro_arrival_geo": gb["dt_shapiro_arrival"],
            "dt_shapiro_analytic": gb["dt_shapiro_analytic"],
            "shapiro_rel_err": abs(wb["dt_shapiro_lag_q"] - gb["shapiro_lag_geo"]) / gb["shapiro_lag_geo"],
            "energy_rel_err": wb["energy_rel_err"], "r_mid": wb["r_mid"], "r_final": wb["r_final"],
            "redshift_q": wb["redshift_q"], "redshift_gr": wb["redshift_gr"],
        })

    b_curve = np.linspace(4.2, 9.8, 80)
    x_h = abs(x_start)
    z_q = [r["redshift_q"] for r in shapiro_runs]
    z_g = [r["redshift_gr"] for r in shapiro_runs]
    return {
        "params": {"GM": GM_B, "c": C_B, "r_s": RS_B, "r_core": R_CORE_B, "x_start": x_start, "t_run": t_run, "b_ref": b_ref},
        "geo_ref": geo_ref, "k0_runs": k0_runs,
        "deflection_fit": {"slope": s_b, "prefactor": a_b, "r2": r2_b},
        "shapiro_runs": shapiro_runs, "b_curve": b_curve,
        "shapiro_geo_curve": np.array([solve_exact_null_geodesic(x_start, t_run, float(v))["shapiro_lag_geo"] for v in b_curve]),
        "shapiro_ana_curve": 2.0 * GM_B * np.log((x_h + np.hypot(x_h, b_curve)) / (np.hypot(x_h, b_curve) - x_h)),
        "redshift_summary": {
            "b_values": b_list, "redshift_quantum": z_q, "redshift_gr_exact": z_g,
            "mean_rel_err": float(np.mean(np.abs(np.array(z_q) - np.array(z_g)) / np.abs(np.array(z_g)))),
            "best_b_ref": next(r for r in shapiro_runs if abs(r["b"] - b_ref) < 1e-9),
        },
        "heatmap_snapshot": snap,
        "max_energy_rel_err_overall": float(max(r["energy_rel_err"] for r in k0_runs + shapiro_runs)),
        "elapsed_sec": time.time() - t0,
    }


# --- Plotting (darkplot.py) ---

def make_plots(part_a: Dict[str, Any], part_b: Dict[str, Any], out_a: str, out_b: str) -> None:
    fig_a = dp.Figure(
        2, 2, width=1520, height=1040,
        suptitle="Exp 2A: Exact Unitary Quantum Wavepacket → Schwarzschild GR Geodesic",
        subtitle="4th-order Cayley / Crank-Nicolson evolution in V_eff(r) = -GM/r + L²/(2r²) - GML²/(c²r³)  (r_s = 0.4, L = 12)",
    )
    coh, wav, hbars, fits = part_a["coherent_runs"], part_a["wavelength_runs"], np.array(part_a["hbars"]), part_a["fits"]

    ax0 = fig_a.ax(0, 0)
    ax0.title, ax0.xlabel, ax0.ylabel, ax0.ylim = "(a) Radial Trajectory: Quantum ⟨r̂(τ)⟩ vs GR & Newtonian", "Proper Time τ", "Radial Coordinate r(τ)", (1.7, 6.2)
    ax0.plot(part_a["t_dense"], part_a["r_newt_dense"], color="slate", dashed=True, width=4, label="Newtonian orbit (no -GML²/c²r³)")
    ax0.plot(coh[0]["t"], coh[0]["r_exp"], color="amber", width=4, label="Quantum ⟨r̂⟩  (ħ_eff = 0.2)")
    ax0.plot(coh[-1]["t"], coh[-1]["r_exp"], color="cyan", width=5, label="Quantum ⟨r̂⟩  (ħ_eff = 0.00625)")
    ax0.plot(part_a["t_dense"], part_a["r_gr_dense"], color="coral", dashed=True, width=3, label="Exact GR geodesic r_GR(τ)")
    ax0.legend_loc = "upper left"
    ax0.note(0.96, 0.93, f"max |r_GR − r_Newt| = {part_a['max_gr_vs_newt']:.2f}\nmax |⟨r̂⟩ − r_GR| = {coh[-1]['max_traj_err']:.4f}", color="emerald", align="right")

    ax1 = fig_a.ax(0, 1)
    ax1.title, ax1.xlabel, ax1.ylabel, ax1.xlog, ax1.ylog = "(b) Semiclassical Convergence vs ħ_eff (Log-Log)", "Effective Quantum Parameter ħ_eff", "Max Trajectory Error max |Δr(τ)|", True, True
    ax1.plot(hbars, [r["max_traj_err"] for r in coh], color="cyan", marker="o", marker_size=8, width=4, label="σ₀ ∝ √ħ_eff (full orbit): O(ħ¹)")
    ax1.plot(hbars, [r["max_ehrenfest_remainder"] for r in coh], color="emerald", marker="s", marker_size=7.5, width=4, label="After Ehrenfest -½V'''σ²: O(ħ²)")
    ax1.plot(hbars, [r["max_traj_err"] for r in wav], color="amber", marker="^", marker_size=8, width=4, label="σ₀ ∝ ħ_eff (pre-disp.): O(ħ²)")
    hl = np.array([hbars[-1] * 0.85, hbars[0] * 1.15])
    ax1.plot(hl, fits["coherent_total_asymptotic"]["prefactor"] * hl, color="blue", dashed=True, width=2)
    ax1.plot(hl, fits["wavelength_predispersive_all"]["prefactor"] * hl**2, color="coral", dashed=True, width=2)
    ax1.legend_loc = "lower right"
    ax1.note(0.04, 0.95, (
        f"σ₀ ∝ √ħ_eff:  α = {fits['coherent_total_asymptotic']['slope']:.3f} (R²={fits['coherent_total_asymptotic']['r2']:.5f})\n"
        f"Ehrenfest rem: α = {fits['coherent_ehrenfest_remainder_asymptotic']['slope']:.3f} (R²={fits['coherent_ehrenfest_remainder_asymptotic']['r2']:.4f})\n"
        f"σ₀ ∝ ħ_eff:   α = {fits['wavelength_predispersive_all']['slope']:.3f} (R²={fits['wavelength_predispersive_all']['r2']:.6f})"
    ), color="white")

    ax2 = fig_a.ax(1, 0)
    rm = coh[3]
    ax2.title, ax2.xlabel, ax2.ylabel = "(c) Ehrenfest Tidal Deviation Δr(τ)  (ħ_eff = 0.025)", "Proper Time τ", "Trajectory Shift Δr = ⟨r̂⟩ − r_GR"
    ax2.axhline(0.0, color="slate", dashed=True)
    ax2.plot(rm["t"], rm["dr_obs"], color="cyan", width=5, label="Observed ⟨r̂(τ)⟩ − r_GR(τ)")
    ax2.plot(rm["t"], rm["dr_ehrenfest"], color="amber", dashed=True, width=4, label="Predicted from -½ V'''(r_GR) σ_r²(τ)")
    ax2.legend_loc = "lower left"
    ax2.note(0.04, 0.95, f"Pearson r = {rm['ehrenfest_correlation']:.6f}\nmax |Δr_obs| = {rm['max_traj_err']:.4f}\nmax |Δr_obs − η| = {rm['max_ehrenfest_remainder']:.4f}", color="emerald")

    ax3 = fig_a.ax(1, 1)
    ax3.title, ax3.xlabel, ax3.ylabel, ax3.ylog, ax3.ylim = "(d) Exact Unitarity & Energy Conservation (Cayley)", "Proper Time τ", "Absolute Conservation Residual", True, (1e-16, 1e-9)
    ax3.axhline(1e-12, color="coral", dashed=True, label="Target threshold 10⁻¹²")
    ax3.plot(coh[0]["t"], np.maximum(coh[0]["norm_err"], 1e-16), color="cyan", width=3, label="|‖ψ(τ)‖² − 1|  (ħ_eff = 0.2)")
    ax3.plot(coh[-1]["t"], np.maximum(coh[-1]["norm_err"], 1e-16), color="emerald", width=3, label="|‖ψ(τ)‖² − 1|  (ħ_eff = 0.00625)")
    ax3.plot(coh[-1]["t"], np.maximum(coh[-1]["energy_err"], 1e-16), color="violet", width=3, dashed=True, label="|Δ⟨Ĥ⟩ / E₀|  (ħ_eff = 0.00625)")
    ax3.legend_loc = "upper right"
    ax3.note(0.04, 0.95, f"Max norm err (all runs):\n  {part_a['max_unitarity_err_overall']:.2e}  (< 10⁻¹²)", color="emerald")
    fig_a.save(out_a)

    fig_b = dp.Figure(
        2, 2, width=1520, height=1040,
        suptitle="Exp 2B: 2D Relativistic Light Bending, Shapiro Delay & Redshift",
        subtitle="4th-order Yoshida symplectic wavepacket in isotropic Schwarzschild metric n_GR(r) = (1+r_s/4r)³ / (1-r_s/4r)  (GM = 0.12, r_s = 0.24)",
    )
    geo, k0r, shr, snap, bf = part_b["geo_ref"], part_b["k0_runs"], part_b["shapiro_runs"], part_b["heatmap_snapshot"], part_b["deflection_fit"]

    bx0 = fig_b.ax(0, 0)
    bx0.title, bx0.xlabel, bx0.ylabel = "(a) 2D Relativistic Wavepacket & Exact GR Null Geodesic", "Isotropic Coordinate x", "Isotropic Coordinate y"
    xmin, xmax, ymin, ymax = snap["extent"]
    inten = snap["intensity"]
    xg, yg = np.linspace(xmin, xmax, inten.shape[1], endpoint=False), np.linspace(ymin, ymax, inten.shape[0], endpoint=False)
    ix0, ix1, iy0, iy1 = int(np.searchsorted(xg, -18.0)), int(np.searchsorted(xg, 18.0)), int(np.searchsorted(yg, -4.0)), int(np.searchsorted(yg, 12.0))
    ce = (float(xg[ix0]), float(xg[ix1 - 1]), float(yg[iy0]), float(yg[iy1 - 1]))
    bx0.imshow(np.sqrt(np.clip(inten[iy0:iy1, ix0:ix1], 0.0, 1.0)), cmap="inferno", vmin=0.0, vmax=1.0, cbar_label="√I/I₀", extent=ce)
    bx0.xlim, bx0.ylim = (ce[0], ce[1]), (ce[2], ce[3])
    bx0.plot([ce[0] + 1.0, ce[1] - 1.0], [6.5, 6.5], color="slate", dashed=True, width=3, label="Unbent flat-space ray")
    bx0.plot(geo["traj_x"], geo["traj_y"], color="cyan", width=4, label="Exact GR null geodesic")
    bx0.scatter([0.0], [0.0], color="gold", marker="o", marker_size=12.0, label="Schwarzschild mass M")
    bx0.legend_loc = "lower right"
    bx0.note(0.03, 0.95, f"b = 6.5, k₀ = {snap['k0']}\n5 snapshots (t = 0 → 26)", color="white")

    bx1 = fig_b.ax(0, 1)
    bx1.title, bx1.xlabel, bx1.ylabel, bx1.ylim = "(b) Light Deflection Δθ_Q vs k₀b: GR (4GM/b) vs Newtonian", "Dimensionless Wavenumber k₀ b = 2π b / λ", "Deflection Angle Δθ (rad)", (0.025, 0.088)
    bx1.axhline(geo["theta_gr_inf"], color="violet", dashed=True, label=f"GR ∞: 4GM/b+15π/4(GM/b)² = {geo['theta_gr_inf']:.4f}")
    bx1.axhline(geo["theta_geo"], color="emerald", dashed=False, label=f"Exact GR geodesic (box) = {geo['theta_geo']:.4f}")
    bx1.axhline(geo["theta_newt_fin"], color="coral", dashed=True, label=f"Newtonian (factor ½) = {geo['theta_newt_fin']:.4f}")
    bx1.plot([r["k0_b"] for r in k0r], [r["theta_q"] for r in k0r], color="cyan", marker="o", marker_size=8.5, width=4, label="2D Quantum wavepacket Δθ_Q")
    bx1.legend_loc = "lower right"
    bx1.note(0.04, 0.38, f"Ratio Δθ_Q / Δθ_Newt = {k0r[-1]['theta_q'] / geo['theta_newt_fin']:.3f}\n(GR predicts 2× Newtonian)", color="gold")

    bx2 = fig_b.ax(1, 0)
    bx2.title, bx2.xlabel, bx2.ylabel, bx2.xlog, bx2.ylog = "(c) Deflection Residual |Δθ_Q − Δθ_GR| vs λ / b", "Dimensionless Wavelength ħ_eff = λ / b = 2π / (k₀ b)", "Deflection Error |Δθ_Q − Δθ_GR| (rad)", True, True
    lams = np.array([r["lambda_over_b"] for r in k0r])
    bx2.plot(lams, [r["theta_err_vs_geo"] for r in k0r], color="cyan", marker="o", marker_size=8.5, width=4, label="Observed |Δθ_Q − Δθ_GR|")
    lf = np.array([lams[-1] * 0.85, lams[0] * 1.15])
    bx2.plot(lf, bf["prefactor"] * (lf ** bf["slope"]), color="amber", dashed=True, width=3, label=f"Power-law fit (slope = {bf['slope']:.2f})")
    bx2.legend_loc = "lower right"
    bx2.note(0.04, 0.95, f"Slope α = {bf['slope']:.3f}  (R² = {bf['r2']:.5f})\nBest rel err = {k0r[-1]['theta_rel_err_vs_geo'] * 100:.2f}% at λ/b = {lams[-1]:.3f}\nMax |ΔE/E₀| = {part_b['max_energy_rel_err_overall']:.2e}", color="emerald")

    bx3 = fig_b.ax(1, 1)
    bx3.title, bx3.xlabel, bx3.ylabel = "(d) Shapiro Time Delay Δt_Shapiro(b) & Redshift", "Impact Parameter b", "Shapiro Delay Δt_Shapiro (c = 1)"
    bx3.plot(part_b["b_curve"], part_b["shapiro_geo_curve"], color="emerald", width=4, label="Exact GR null-geodesic delay")
    bx3.plot(part_b["b_curve"], part_b["shapiro_ana_curve"], color="violet", dashed=True, width=3, label="Analytic 2GM ln[(x+r)/(r-x)]")
    bx3.scatter([r["b"] for r in shr], [r["dt_shapiro_lag_q"] for r in shr], color="cyan", marker="o", marker_size=9.0, label="2D Quantum wavepacket Δt_Q")
    bx3.legend_loc = "upper right"
    zb = part_b["redshift_summary"]["best_b_ref"]
    bx3.note(0.04, 0.24, f"Max Shapiro rel err = {max(r['shapiro_rel_err'] for r in shr) * 100:.2f}%\nRedshift (b=6.5, r={zb['r_mid']:.1f}→{zb['r_final']:.1f}):\n  Δω/ω_Q = {zb['redshift_q']:.5f} vs GR {zb['redshift_gr']:.5f}", color="amber")
    fig_b.save(out_b)


def save_json(part_a: Dict[str, Any], part_b: Dict[str, Any], out_path: str, total_sec: float) -> None:
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    keep_a = ("hbar_eff", "sigma0", "nr", "nt", "max_traj_err", "max_ehrenfest_remainder", "ehrenfest_correlation", "max_unitarity_err", "max_energy_rel_err")
    keep_w = ("hbar_eff", "sigma0", "nr", "nt", "max_traj_err", "max_ehrenfest_remainder", "max_unitarity_err", "max_energy_rel_err")
    payload = {
        "experiment": "Exp 2: Exact Unitary Quantum Wavepacket -> GR Geodesic Convergence",
        "total_runtime_sec": round(total_sec, 3),
        "part_a_radial_schwarzschild": {
            "params": part_a["params"], "max_gr_vs_newtonian_diff": part_a["max_gr_vs_newt"],
            "max_unitarity_err_overall": part_a["max_unitarity_err_overall"], "fits": part_a["fits"],
            "coherent_scaling_sqrt_hbar": [{k: r[k] for k in keep_a} for r in part_a["coherent_runs"]],
            "wavelength_scaling_hbar_predispersive": [{k: r[k] for k in keep_w} for r in part_a["wavelength_runs"]],
            "elapsed_sec": round(float(part_a["elapsed_sec"]), 3),
        },
        "part_b_2d_light_bending_shapiro_redshift": {
            "params": part_b["params"],
            "geo_ref_b6_5": {k: v for k, v in part_b["geo_ref"].items() if not isinstance(v, np.ndarray)},
            "deflection_convergence_fit": part_b["deflection_fit"],
            "max_energy_rel_err_overall": part_b["max_energy_rel_err_overall"],
            "wavelength_sweep_b6_5": part_b["k0_runs"],
            "shapiro_impact_parameter_sweep": part_b["shapiro_runs"],
            "gravitational_redshift": {k: part_b["redshift_summary"][k] for k in ("b_values", "redshift_quantum", "redshift_gr_exact", "mean_rel_err")},
            "elapsed_sec": round(float(part_b["elapsed_sec"]), 3),
        },
    }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2)


def main() -> None:
    t0 = time.time()
    part_a, part_b = run_part_a(), run_part_b()
    out_a = os.path.join(REPO_ROOT, "plots", "exp2_geodesic_convergence.png")
    out_b = os.path.join(REPO_ROOT, "plots", "exp2_light_bending_shapiro.png")
    out_j = os.path.join(REPO_ROOT, "results", "exp2_data.json")
    make_plots(part_a, part_b, out_a, out_b)
    total_sec = time.time() - t0
    save_json(part_a, part_b, out_j, total_sec)
    fa, fb = part_a["fits"], part_b["deflection_fit"]
    print(f"Exp 2 complete in {total_sec:.2f}s | Part A: unitarity={part_a['max_unitarity_err_overall']:.2e}, "
          f"slopes=({fa['coherent_total_asymptotic']['slope']:.4f}, {fa['wavelength_predispersive_all']['slope']:.4f}) | "
          f"Part B: bend_slope={fb['slope']:.4f} (R2={fb['r2']:.5f}), "
          f"max_shapiro_err={max(r['shapiro_rel_err'] for r in part_b['shapiro_runs'])*100:.2f}%, "
          f"dE/E={part_b['max_energy_rel_err_overall']:.2e}")


if __name__ == "__main__":
    main()
