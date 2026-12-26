"""Exp 12: Dark Matter via QM Scale-Up — Verlinde Emergent Gravity Audit & Quantum BEC/Fuzzy DM."""
from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Dict, Tuple
import numpy as np
from scipy.linalg import eigh_tridiagonal

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH, DATA_PATH = os.path.join(ROOT, "plots", "exp12_dark_matter_qm_scaleup.png"), os.path.join(ROOT, "results", "exp12_data.json")
rlist = lambda a, d=6: [round(float(v), d) for v in a]
r2_score = lambda y, yp: float(1.0 - np.sum((y - yp) ** 2) / np.sum((y - np.mean(y)) ** 2))

G_SI, C_SI, MSUN, KPC, AU = 6.67430e-11, 2.99792458e8, 1.98847e30, 3.0856775814913673e19, 1.495978707e11
H0_SI = 67.4e3 / (1.0e3 * KPC)
A0_V, AM_V, G_DAG = C_SI * H0_SI, C_SI * H0_SI / 6.0, 1.20e-10

def galaxy_accel(r_m: np.ndarray, mb_msun: float) -> Tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    mb, rd = mb_msun * MSUN, 3.0 * KPC * (mb_msun / 6.0e10) ** 0.25
    fb = 0.18 / (1.0 + (3.0e9 / mb_msun) ** 0.8)
    md, mh, ah, x = (1.0 - fb) * mb, fb * mb, 0.2 * rd, r_m / rd
    m_enc = md * (1.0 - (1.0 + x) * np.exp(-x)) + mh * (r_m / (r_m + ah)) ** 2
    dm_dr = md * (r_m / rd ** 2) * np.exp(-x) + mh * (2.0 * r_m * ah / (r_m + ah) ** 3)
    g_b = G_SI * m_enc / (r_m ** 2)
    m_d = np.sqrt(np.maximum(0.0, (A0_V * r_m ** 2 / (6.0 * G_SI)) * (m_enc + r_m * dm_dr)))
    g_v = g_b + G_SI * m_d / (r_m ** 2)
    z = np.sqrt(np.maximum(g_b / G_DAG, 1e-30))
    return g_b, g_v, np.where(z > 40.0, g_b, g_b / (-np.expm1(-z))), rd / KPC

def run_part_a() -> Dict[str, Any]:
    r_kpc = np.linspace(0.3, 45.0, 220)
    r_m, curves = r_kpc * KPC, {}
    for name, mb in [("milky_way", 6.0e10), ("dwarf", 2.0e8)]:
        gb, gv, gr, rd_kpc = galaxy_accel(r_m, mb)
        curves[name] = {"mb_msun": mb, "rd_kpc": rd_kpc, "v_newton_kms": rlist(np.sqrt(r_m * gb) / 1e3, 3), "v_verlinde_kms": rlist(np.sqrt(r_m * gv) / 1e3, 3), "v_rar_kms": rlist(np.sqrt(r_m * gr) / 1e3, 3)}
    masses = np.geomspace(1.0e7, 1.0e12, 15)
    btfr, rar_gb, rar_gv, rar_gr = [], [], [], []
    for mb in masses:
        rd_kpc = 3.0 * (mb / 6.0e10) ** 0.25
        r_asy = np.array([max(25.0 * rd_kpc, 60.0 * math.sqrt(G_SI * mb * MSUN / AM_V) / KPC) * KPC])
        _, gv_f, gr_f, _ = galaxy_accel(r_asy, float(mb))
        btfr.append({"mb_msun": float(mb), "rd_kpc": rd_kpc, "v_flat_verlinde_kms": float(math.sqrt(r_asy[0] * gv_f[0]) / 1e3), "v_flat_rar_kms": float(math.sqrt(r_asy[0] * gr_f[0]) / 1e3)})
        gb_s, gv_s, gr_s, _ = galaxy_accel(np.geomspace(0.4 * rd_kpc, 18.0 * rd_kpc, 14) * KPC, float(mb))
        rar_gb.extend(gb_s.tolist()); rar_gv.extend(gv_s.tolist()); rar_gr.extend(gr_s.tolist())
    lmb, lv_v, lv_r = np.log(masses), np.log([r["v_flat_verlinde_kms"] for r in btfr]), np.log([r["v_flat_rar_kms"] for r in btfr])
    sl_v, int_v = np.polyfit(lv_v, lmb, 1)
    sl_r, r2_v = float(np.polyfit(lv_r, lmb, 1)[0]), r2_score(lmb, int_v + sl_v * lv_v)
    cassini, solar = 1.0e-8, {}
    for planet, r_au in [("earth", 1.0), ("saturn", 9.54)]:
        gb_p = G_SI * MSUN / (r_au * AU) ** 2
        dv_v = math.sqrt(AM_V / gb_p)
        solar[planet] = {"r_au": r_au, "g_B_ms2": gb_p, "verlinde_dg_over_gB": dv_v, "rar_log10_dg_over_gB": -math.sqrt(gb_p / G_DAG) / math.log(10.0), "cassini_bound": cassini, "verlinde_tension_factor": dv_v / cassini, "verlinde_violation_dex": math.log10(dv_v / cassini)}
    return {"H0_kms_Mpc": 67.4, "a0_ms2": A0_V, "aM_ms2": AM_V, "g_dagger_ms2": G_DAG, "r_kpc": rlist(r_kpc, 3), "curves": curves, "btfr": btfr, "btfr_slope_verlinde": float(sl_v), "btfr_slope_rar": sl_r, "btfr_r2_verlinde": r2_v, "rar_sample": {"g_B": rar_gb, "g_verlinde": rar_gv, "g_rar": rar_gr}, "solar_system_audit": solar}

def solve_sp_soliton(hb: float, n_grid: int = 3000, r_max: float = 64.0) -> Dict[str, Any]:
    dr = r_max / (n_grid + 1)
    r = np.arange(1, n_grid + 1, dtype=np.float64) * dr
    u = r * np.exp(-0.5 * (r / (1.8 * hb ** 2)) ** 2)
    u /= math.sqrt(float(4.0 * math.pi * np.sum(u ** 2) * dr))
    def poisson(uv: np.ndarray) -> np.ndarray:
        f = 4.0 * math.pi * uv ** 2
        g = f / r
        return -(((np.cumsum(f) - 0.5 * f) * dr) / r + (np.cumsum(g[::-1])[::-1] - 0.5 * g) * dr)
    phi, e_prev, rho_prev = poisson(u), 0.0, (u / r) ** 2
    off, kin_diag = np.full(n_grid - 1, -0.5 * hb ** 2 / dr ** 2, dtype=np.float64), hb ** 2 / dr ** 2
    res_e, res_rho, iters, e_val = 1.0, 1.0, 0, 0.0
    for it in range(1, 250):
        ev, vec = eigh_tridiagonal(kin_diag + phi, off, select="i", select_range=(0, 0))
        e_val, u = float(ev[0]), vec[:, 0]
        if u[0] < 0.0:
            u = -u
        u /= math.sqrt(float(4.0 * math.pi * np.sum(u ** 2) * dr))
        rho = (u / r) ** 2
        res_e, res_rho = abs(e_val - e_prev) / max(abs(e_val), 1e-15), float(np.max(np.abs(rho - rho_prev)) / max(float(np.max(rho)), 1e-30))
        phi = 0.45 * phi + 0.55 * poisson(u)
        e_prev, rho_prev, iters = e_val, rho, it
        if max(res_e, res_rho) < 1.0e-10:
            break
    rho, rho0 = (u / r) ** 2, float(((4.0 * (u[0] / r[0]) - (u[1] / r[1])) / 3.0) ** 2)
    idx = int(np.argmax(rho < 0.5 * rho0))
    r_prev, v_prev = (0.0, rho0) if idx == 0 else (float(r[idx - 1]), float(rho[idx - 1]))
    rc = r_prev + (0.5 * rho0 - v_prev) * (float(r[idx]) - r_prev) / (float(rho[idx]) - v_prev)
    mask = r <= 3.5 * rc
    r2_sc = r2_score(rho[mask], rho0 * (1.0 + 0.091 * (r[mask] / rc) ** 2) ** (-8.0))
    k_eng = float(4.0 * math.pi * np.sum(0.5 * hb ** 2 * (np.diff(np.concatenate(([0.0], u, [0.0]))) / dr) ** 2) * dr)
    w_eng = float(2.0 * math.pi * np.sum(u ** 2 * poisson(u)) * dr)
    rp = np.geomspace(max(dr, 0.04 * rc), min(r_max, 5.5 * rc), 80)
    return {"hbar_eff": hb, "E_eigen": e_val, "r_c": rc, "rho_0": rho0, "r2_schive": r2_sc, "virial_err": abs(2.0 * k_eng + w_eng) / abs(w_eng), "iters": iters, "res_e": res_e, "res_rho": res_rho, "r_plot": rlist(rp, 5), "rho_plot": rlist(np.interp(rp, r, rho), 8)}

def run_bullet_cluster() -> Dict[str, Any]:
    L, N, hb, g_grav, x0, v0, w = 44.0, 512, 1.0, 1.5, 6.2, 3.2, 1.50
    dx = L / N
    x, k = np.linspace(-0.5 * L, 0.5 * L, N, endpoint=False), 2.0 * math.pi * np.fft.fftfreq(N, d=dx)
    inv_k2 = np.where(k != 0.0, 1.0 / np.where(k != 0.0, k ** 2, 1.0), 0.0)
    psi = (1.0 / np.cosh((x + x0) / w)) * np.exp(1j * v0 * x / hb) + (1.0 / np.cosh((x - x0) / w)) * np.exp(-1j * v0 * x / hb)
    psi /= math.sqrt(float(np.sum(np.abs(psi) ** 2) * dx))
    rho_g = np.exp(-0.5 * ((x + x0) / 1.1) ** 2) + np.exp(-0.5 * ((x - x0) / 1.1) ** 2)
    rho_g /= float(np.sum(rho_g) * dx)
    mom_g = rho_g * (v0 * np.tanh(-x / 0.8))
    dt, n_steps, cs, nu, f_gas = 0.004, 780, 0.9, 0.14, 0.25
    kin_half = np.exp(-0.5j * (0.5 * hb * k ** 2) * dt)
    max_norm_err, mid_fringe, rho_mid = 0.0, 0.0, np.zeros_like(x)
    phi_1d = lambda dens: np.real(np.fft.ifft(-2.0 * g_grav * np.fft.fft(dens - np.mean(dens)) * inv_k2))
    rstep = lambda u, f, am: (dt / dx) * ((fh := 0.5 * (f + np.roll(f, -1)) - 0.5 * am * (np.roll(u, -1) - u)) - np.roll(fh, 1)) - nu * dt / dx ** 2 * (np.roll(u, -1) - 2.0 * u + np.roll(u, 1))
    for step in range(1, n_steps + 1):
        psi = np.fft.ifft(np.fft.fft(psi) * kin_half)
        phi_tot = phi_1d(np.abs(psi) ** 2) + f_gas * phi_1d(rho_g)
        psi = np.fft.ifft(np.fft.fft(psi * np.exp(-1j * phi_tot * dt / hb)) * kin_half)
        max_norm_err = max(max_norm_err, abs(float(np.sum(np.abs(psi) ** 2) * dx) - 1.0))
        v_g = mom_g / np.maximum(rho_g, 1e-8)
        amax, dphi = np.maximum(np.abs(v_g) + cs, np.abs(np.roll(v_g, -1)) + cs), (np.roll(phi_tot, -1) - np.roll(phi_tot, 1)) / (2.0 * dx)
        f2 = mom_g * v_g + cs ** 2 * rho_g
        rho_g = np.maximum(1e-8, rho_g - rstep(rho_g, mom_g, amax))
        mom_g = mom_g - rstep(mom_g, f2, amax) - dt * rho_g * dphi
        if step == int(round((x0 / v0) / dt)):
            rho_mid = np.abs(psi) ** 2
            core = rho_mid[np.abs(x) < 2.2]
            mid_fringe = float((np.max(core) - np.min(core)) / (np.max(core) + np.min(core)))
    rho_dm = np.abs(psi) ** 2
    well = lambda d: (w0 := -phi_1d(d)) - float(np.min(w0))
    depth_dm, depth_modgr = well(rho_dm), well(rho_g)
    pos = x > 0.5
    x_dm_dens, x_dm_pot, x_gas, x_modgr = float(x[pos][np.argmax(rho_dm[pos])]), float(x[pos][np.argmax(depth_dm[pos])]), float(x[np.argmax(rho_g)]), float(x[np.argmax(depth_modgr)])
    return {"t_end": dt * n_steps, "x0": x0, "v0": v0, "max_unitarity_err": max_norm_err, "gas_mass_end": float(np.sum(rho_g) * dx), "collision_fringe_visibility": mid_fringe, "x_dm_density_peak": x_dm_dens, "x_dm_potential_peak": x_dm_pot, "x_gas_peak": x_gas, "delta_x_offset_dm_pot": abs(x_dm_pot - x_gas), "delta_x_offset_dm_dens": abs(x_dm_dens - x_gas), "delta_x_offset_modgr": abs(x_modgr - x_gas), "x": rlist(x[::2], 3), "rho_dm": rlist(rho_dm[::2], 5), "rho_dm_mid": rlist(rho_mid[::2], 5), "rho_gas": rlist(rho_g[::2], 5), "depth_dm": rlist(depth_dm[::2] / max(float(np.max(depth_dm)), 1e-12), 5), "depth_modgr": rlist(depth_modgr[::2] / max(float(np.max(depth_modgr)), 1e-12), 5)}

def run_part_b() -> Dict[str, Any]:
    solitons = [solve_sp_soliton(hb) for hb in (0.35, 0.50, 0.70, 1.00, 1.40)]
    lhb = np.log([s["hbar_eff"] for s in solitons])
    return {"solitons": solitons, "slope_rc_vs_hbar": float(np.polyfit(lhb, np.log([s["r_c"] for s in solitons]), 1)[0]), "slope_rho0_vs_hbar": float(np.polyfit(lhb, np.log([s["rho_0"] for s in solitons]), 1)[0]), "min_r2_schive": float(min(s["r2_schive"] for s in solitons)), "max_scf_residual": float(max(max(s["res_e"], s["res_rho"]) for s in solitons)), "bullet_cluster": run_bullet_cluster()}

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1680, height=1180, suptitle="Exp 12: Dark Matter via QM Scale-Up — Verlinde Audit vs. Quantum Condensate", subtitle="Part A: Entropic Gravity, RAR, BTFR & Solar-System Screening Tension  |  Part B: 3D Schrödinger-Poisson Soliton & Quantum Bullet Cluster")
    r_kpc, mw, dw = np.array(pa["r_kpc"]), pa["curves"]["milky_way"], pa["curves"]["dwarf"]
    ax0 = Axes("(a) Galactic Rotation Curves: Newtonian vs Verlinde & RAR", "Galactocentric Radius r (kpc)", "Circular Velocity v(r) (km/s)", xlim=(0.0, 45.5), ylim=(0.0, 315.0))
    ax0.legend_loc = "upper right"
    for y, c, w, d, lb in [(mw["v_newton_kms"], "slate", 3, True, "MW Newtonian (Kepler dropoff)"), (mw["v_verlinde_kms"], "cyan", 4, False, "MW Verlinde Emergent (6×10¹⁰ M☉)"), (mw["v_rar_kms"], "amber", 3, True, "MW Empirical RAR (g†=1.2e-10)"), (dw["v_newton_kms"], "violet", 2, True, "Dwarf Newtonian (2×10⁸ M☉)"), (dw["v_verlinde_kms"], "emerald", 4, False, "Dwarf Verlinde Emergent")]:
        ax0.plot(r_kpc, y, color=c, width=w, dashed=d, label=lb)
    ax0.note(0.03, 0.96, f"H₀ = 67.4 km/s/Mpc → a_M = cH₀/6 = {pa['aM_ms2']:.2e} m/s²\nFlat outer v_c reproduced for both MW & dwarf", color="white", align="left")
    rs, gb_grid = pa["rar_sample"], np.geomspace(1.0e-13, 2.0e-8, 200)
    ax1 = Axes("(b) Radial Acceleration Relation, BTFR & Solar System Audit", "Baryonic Acceleration g_B (m/s²)", "Observed Acceleration g_obs (m/s²)", xlog=True, ylog=True, xlim=(1.0e-13, 3.0e-8), ylim=(2.0e-12, 3.0e-8))
    ax1.legend_loc = "upper left"
    ax1.plot(gb_grid, gb_grid, color="slate", dashed=True, width=3, label="1:1 Newtonian (No DM)")
    ax1.plot(gb_grid, gb_grid / (-np.expm1(-np.sqrt(gb_grid / G_DAG))), color="amber", width=4, label="Empirical McGaugh RAR")
    ax1.plot(gb_grid, gb_grid + np.sqrt(AM_V * gb_grid), color="cyan", dashed=True, width=3, label="Verlinde Point-Mass Limit")
    ax1.scatter(rs["g_B"][::3], rs["g_verlinde"][::3], color="emerald", marker="o", marker_size=5.0, label="15-Galaxy Verlinde Disk+Bulge")
    ss = pa["solar_system_audit"]
    ax1.note(0.97, 0.28, f"BTFR slope d(ln M_b)/d(ln v_f) = {pa['btfr_slope_verlinde']:.3f} (exact 4.000)\nSOLAR-SYSTEM AUDIT (Cassini < 10⁻⁸):\nSaturn (9.54 AU): Verlinde Δg/g={ss['saturn']['verlinde_dg_over_gB']:.2e} (+{ss['saturn']['verlinde_violation_dex']:.1f} dex!)\nEarth  (1.00 AU): Verlinde Δg/g={ss['earth']['verlinde_dg_over_gB']:.2e} (+{ss['earth']['verlinde_violation_dex']:.1f} dex!)\nRAR exp(−√(g/g†)): Saturn 10⁻³²⁰ (passes)", color="coral", align="right")
    ax2 = Axes("(c) 3D Schrödinger-Poisson Soliton & ℏ_eff² Core Scaling", "Dimensionless Radius r (G = M = 1)", "Condensate Density ρ(r) = |ψ(r)|²", xlog=True, ylog=True, xlim=(0.03, 18.0), ylim=(1.0e-7, 9.0))
    ax2.legend_loc = "lower left"
    for s, col in zip(pb["solitons"], ["coral", "amber", "emerald", "cyan", "violet"]):
        ax2.plot(s["r_plot"], s["rho_plot"], color=col, width=4, label=f"ℏ_eff={s['hbar_eff']:.2f} (r_c={s['r_c']:.2f})")
    s_ref = pb["solitons"][3]
    r_sc = np.array(s_ref["r_plot"])
    ax2.scatter(r_sc[::5], s_ref["rho_0"] * (1.0 + 0.091 * (r_sc[::5] / s_ref["r_c"]) ** 2) ** (-8.0), color="white", marker="o", marker_size=5.0, label="Schive Fit (ℏ=1.00)")
    r_nfw = np.geomspace(0.04, 3.0, 40)
    ax2.plot(r_nfw, 0.025 / r_nfw, color="slate", dashed=True, width=3, label="Classical NFW 1/r Cusp")
    ax2.note(0.97, 0.96, f"Exact Scaling: r_c ∝ ℏ_eff^{pb['slope_rc_vs_hbar']:.3f} (th 2.00)\nρ₀ ∝ ℏ_eff^{pb['slope_rho0_vs_hbar']:.3f} (th −6.00)\nSchive R² ≥ {pb['min_r2_schive']:.5f} | SCF ≤ {pb['max_scf_residual']:.1e}", color="emerald", align="right")
    bc = pb["bullet_cluster"]
    xb = np.array(bc["x"])
    ax3 = Axes("(d) Quantum Bullet Cluster: Wave DM vs Stalled Gas & Mod-GR", "Collision Axis x (collision + post-collision)", "Normalized Density & Potential Well Depth", xlim=(-16.0, 16.0), ylim=(-0.03, 1.32))
    ax3.legend_loc = "upper right"
    ax3.axvline(0.0, color="slate", dashed=True)
    ax3.plot(xb, np.array(bc["rho_dm_mid"]) / max(bc["rho_dm_mid"]), color="violet", width=2, label="DM |ψ|² at t_coll (wave fringes)")
    ax3.plot(xb, np.array(bc["rho_dm"]) / max(bc["rho_dm"]), color="cyan", width=4, label="DM |ψ|² post-collision (passes)")
    ax3.plot(xb, bc["depth_dm"], color="blue", dashed=True, width=3, label="Quantum DM Potential Well −Φ_DM")
    ax3.plot(xb, np.array(bc["rho_gas"]) / max(bc["rho_gas"]), color="coral", width=4, label="Shocked Baryonic Gas (stalls x=0)")
    ax3.plot(xb, bc["depth_modgr"], color="amber", dashed=True, width=3, label="Baryon-Locked Mod-GR Well (Δx=0)")
    ax3.note(0.03, 0.96, f"DM Pot. Offset Δx = {bc['delta_x_offset_dm_pot']:.2f} (Mod-GR: {bc['delta_x_offset_modgr']:.2f})\nCollision Fringes V = {bc['collision_fringe_visibility']:.3f}\nUnitarity |‖ψ‖²−1| ≤ {bc['max_unitarity_err']:.1e}", color="white", align="left")
    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_part_a(), run_part_b()
    make_plot(pa, pb)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp12_dark_matter_qm_scaleup", "part_a": pa, "part_b": pb}, fh, separators=(",", ":"))
    ss, bc = pa["solar_system_audit"], pb["bullet_cluster"]
    print(f"Exp 12 done in {time.perf_counter()-t0:.2f}s | BTFR_V={pa['btfr_slope_verlinde']:.4f} (R2={pa['btfr_r2_verlinde']:.6f}) BTFR_RAR={pa['btfr_slope_rar']:.4f}")
    print(f"Solar Audit: Saturn Verlinde={ss['saturn']['verlinde_dg_over_gB']:.3e} (+{ss['saturn']['verlinde_violation_dex']:.2f} dex vs 1e-8), Earth={ss['earth']['verlinde_dg_over_gB']:.3e} (+{ss['earth']['verlinde_violation_dex']:.2f} dex), RAR Saturn=10^{ss['saturn']['rar_log10_dg_over_gB']:.1f}")
    print(f"Part B1 Soliton: slope_rc={pb['slope_rc_vs_hbar']:.4f}, slope_rho0={pb['slope_rho0_vs_hbar']:.4f}, min_R2_Schive={pb['min_r2_schive']:.6f}, max_SCF_res={pb['max_scf_residual']:.2e}")
    print(f"Part B2 Bullet: dx_DM_pot={bc['delta_x_offset_dm_pot']:.3f}, dx_DM_dens={bc['delta_x_offset_dm_dens']:.3f}, dx_ModGR={bc['delta_x_offset_modgr']:.3f}, fringe_V={bc['collision_fringe_visibility']:.4f}, unitarity={bc['max_unitarity_err']:.2e}")

if __name__ == "__main__":
    main()
