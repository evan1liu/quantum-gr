"""Exp 14: Beyond-GR Precision Falsifiability Map — PPN/Cassini, Screening, GW170817 & Open IR/UV Windows."""
from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Dict, List, Tuple
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(ROOT, "plots", "exp14_beyond_gr_precision_tests.png")
DATA_PATH = os.path.join(ROOT, "results", "exp14_data.json")

G_SI, C_SI, HBAR_SI, M_SUN = 6.67430e-11, 2.99792458e8, 1.054571817e-34, 1.98847e30
AU_M, PC_M, KPC_M, MPC_M = 1.495978707e11, 3.08567758e16, 3.08567758e19, 3.08567758e22
H0_SI = 67.4e3 / MPC_M
R_SUN, R_S_SUN, L_P = 6.957e8, 2.0 * G_SI * M_SUN / (C_SI ** 2), math.sqrt(HBAR_SI * G_SI / (C_SI ** 3))
A_M, G_DAG = C_SI * H0_SI / 6.0, 1.20e-10
rlist = lambda a, d=6: [round(float(v), d) for v in a]

def ppn_light_deflection(gamma: float, beta: float, m_over_b: float) -> float:
    """Exact isotropic PPN null-geodesic bending angle Delta_theta for M/b (2PN-exact for GR)."""
    a_fn = lambda u: 1.0 - 2.0 * u + 2.0 * beta * (u ** 2)
    b_fn = lambda u: 1.0 + 2.0 * gamma * u + 1.5 * (u ** 2)
    f_rad = lambda u: (b_fn(u) / a_fn(u)) * (m_over_b ** 2) - u ** 2
    u_max = float(brentq(f_rad, m_over_b * 0.5, min(0.24, m_over_b * 2.5), xtol=1e-15))
    def integrand(th: float) -> float:
        u = u_max * math.sin(th)
        return (u_max * math.cos(th)) / math.sqrt(max(f_rad(u), 1e-30))
    val, _ = quad(integrand, 0.0, 0.5 * math.pi, epsabs=1e-13, epsrel=1e-13, limit=200)
    return 2.0 * val - math.pi

def ppn_perihelion_precession(gamma: float, beta: float, rp_m: float, ra_m: float) -> float:
    """Cancellation-free Gauss-Chebyshev exact PPN orbital precession per revolution (radians)."""
    up, ua = 1.0 / rp_m, 1.0 / ra_m
    da_fn = lambda u: 2.0 * u - 2.0 * beta * (u ** 2)  # 1 - A(u), zero 1-1 cancellation
    a_fn = lambda u: 1.0 - da_fn(u)
    b_fn = lambda u: 1.0 + 2.0 * gamma * u + 1.5 * (u ** 2)
    cp, ca = b_fn(up) / a_fn(up), b_fn(ua) / a_fn(ua)
    rhs_p, rhs_a = -cp * da_fn(up), -ca * da_fn(ua)
    det = ca * (up ** 2) - cp * (ua ** 2)
    de = (rhs_a * (up ** 2) - rhs_p * (ua ** 2)) / det
    l2 = (cp * rhs_a - ca * rhs_p) / det
    k = np.arange(1, 65, dtype=np.float64)
    t = np.cos((2.0 * k - 1.0) * math.pi / 128.0)
    u = 0.5 * (up + ua) + 0.5 * (up - ua) * t
    f_u = ((de + da_fn(u)) * b_fn(u)) / (a_fn(u) * l2) - u ** 2
    ratio = ((up - u) * (u - ua)) / f_u
    half_phi = float((math.pi / 64.0) * np.sum(np.sqrt(ratio)))
    return 2.0 * half_phi - 2.0 * math.pi

def run_part_a() -> Dict[str, Any]:
    """Exact PPN light deflection & Mercury-like perihelion precession across Brans-Dicke omega."""
    m_over_b_strong = 1e-3  # clean numerical lever arm, verified identical to weak-field solar limit
    th_gr = ppn_light_deflection(1.0, 1.0, m_over_b_strong)
    th_gr_1pn = 4.0 * m_over_b_strong + (15.0 * math.pi / 4.0) * (m_over_b_strong ** 2)
    # Mercury eccentricity e=0.2056, scaled semi-major axis a/M = 2e4 so 1PN is clean above float floor
    e_m, a_m = 0.2056, 2.0e4
    rp_m, ra_m = a_m * (1.0 - e_m), a_m * (1.0 + e_m)
    prec_gr = ppn_perihelion_precession(1.0, 1.0, rp_m, ra_m)
    prec_gr_1pn = 6.0 * math.pi / (a_m * (1.0 - e_m ** 2))
    omegas = [0.0, 1.0, 5.0, 20.0, 100.0, 500.0, 3000.0, 20000.0, 43478.0, 1e5]
    rows = []
    for w in omegas:
        gam = (1.0 + w) / (2.0 + w)
        th = ppn_light_deflection(gam, 1.0, m_over_b_strong)
        pr = ppn_perihelion_precession(gam, 1.0, rp_m, ra_m)
        rows.append({
            "omega_bd": w, "gamma": gam, "one_minus_gamma": 1.0 - gam,
            "deflection_ratio": th / th_gr, "deflection_err": abs(th / th_gr - 1.0),
            "precession_ratio": pr / prec_gr, "precession_err": abs(pr / prec_gr - 1.0),
            "passes_cassini": abs(1.0 - gam) < 2.3e-5,
        })
    return {
        "m_over_b": m_over_b_strong, "theta_gr_exact": th_gr, "theta_gr_2pn": th_gr_1pn,
        "theta_gr_rel_2pn": abs(th_gr - th_gr_1pn) / th_gr,
        "prec_gr_exact": prec_gr, "prec_gr_1pn": prec_gr_1pn,
        "prec_gr_rel_1pn": abs(prec_gr - prec_gr_1pn) / prec_gr,
        "cassini_gamma_bound": 2.3e-5, "cassini_omega_min": 1.0 / 2.3e-5 - 2.0,
        "fR_unscreened_deflection_err": rows[0]["deflection_err"],
        "brans_dicke_sweep": rows,
    }

def run_part_b() -> Dict[str, Any]:
    """Screening mechanisms, Donoghue 1-loop QG, Verlinde vs RAR across 58 decades (Planck to Galactic)."""
    r_grid = np.geomspace(1e-35, 1e23, 320)
    g_n = G_SI * M_SUN / (r_grid ** 2)
    r_c = C_SI / H0_SI
    r_v = (R_S_SUN * (r_c ** 2)) ** (1.0 / 3.0)  # Solar Vainshtein radius ~ 124 pc
    x_v = r_grid / r_v
    # Exact smooth cubic-Galileon Vainshtein screening: y + x^-3 y^2 = 1 => y = 2 / (1 + sqrt(1 + 4 x^-3))
    vainshtein = (1.0 / 3.0) * (2.0 / (1.0 + np.sqrt(1.0 + 4.0 * np.power(x_v, -3.0))))
    donoghue = (41.0 / (5.0 * math.pi)) * ((L_P / r_grid) ** 2)
    fR_unscreened = np.full_like(r_grid, 1.0 / 3.0)
    verlinde_naive = np.sqrt(A_M / g_n)
    sqrt_ratio = np.sqrt(g_n / G_DAG)
    rar_excess = np.where(sqrt_ratio > 700.0, 0.0, 1.0 / np.expm1(np.clip(sqrt_ratio, 1e-12, 700.0)))
    def eval_at(r_m: float) -> Dict[str, float]:
        gn = G_SI * M_SUN / (r_m ** 2)
        xv = r_m / r_v
        va = (1.0 / 3.0) * (2.0 / (1.0 + math.sqrt(1.0 + 4.0 * (xv ** -3.0))))
        sr = math.sqrt(gn / G_DAG)
        re = 0.0 if sr > 700.0 else 1.0 / math.expm1(sr)
        return {
            "r_m": r_m, "g_N": gn, "vainshtein": va,
            "donoghue_1loop": (41.0 / (5.0 * math.pi)) * ((L_P / r_m) ** 2),
            "verlinde_naive": math.sqrt(A_M / gn), "rar_screened": re,
        }
    return {
        "r_vainshtein_pc": r_v / PC_M, "r_grid_m": [float(v) for v in r_grid],
        "vainshtein": [float(v) for v in vainshtein], "donoghue": [float(v) for v in donoghue],
        "fR_unscreened": [float(v) for v in fR_unscreened],
        "verlinde_naive": [float(v) for v in verlinde_naive], "rar_excess": [float(v) for v in rar_excess],
        "checkpoints": {"earth_1au": eval_at(AU_M), "saturn_9_54au": eval_at(9.54 * AU_M), "wide_1pc": eval_at(PC_M)},
    }

def run_part_c_and_d() -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Part C: GW170817 speed/dispersion bounds. Part D: Curvature-vs-Potential phase diagram."""
    d_gw = 40.0 * MPC_M  # NGC 4993 distance
    t_travel = d_gw / C_SI  # ~4.12e15 s
    dt_obs = 1.74  # seconds between GW170817 merger and GRB 170817A
    alpha_t_bound = 2.0 * dt_obs / t_travel  # |c_T^2 - 1| ~ 2|c_T/c - 1|
    # Massive graviton arrival delay at f = 30 Hz vs 300 Hz over 40 Mpc: dt = (D/2c) (m_g c^2 / h)^2 (f1^-2 - f2^-2)
    h_ev_s = 4.135667696e-15
    f1, f2 = 30.0, 300.0
    mg_grid = np.geomspace(1e-26, 1e-20, 120)
    dt_mg = 0.5 * t_travel * ((mg_grid / h_ev_s) ** 2) * (f1 ** (-2.0) - f2 ** (-2.0))
    mg_bound_ev = float(h_ev_s * math.sqrt(2.0 * dt_obs / (t_travel * (f1 ** (-2.0) - f2 ** (-2.0)))))
    # Horndeski alpha_T arrival lag
    at_grid = np.geomspace(1e-18, 1e-1, 120)
    dt_at = 0.5 * t_travel * at_grid
    # Curvature K = sqrt(R_abcd R^abcd) ~ GM/(r^3 c^2) [m^-2] & potential Phi/c^2 = GM/(r c^2) across regimes
    def pt(name: str, m_kg: float, r_m: float, regime: str) -> Dict[str, Any]:
        phi = G_SI * m_kg / (r_m * C_SI ** 2)
        curv = G_SI * m_kg / ((r_m ** 3) * (C_SI ** 2))
        g_acc = G_SI * m_kg / (r_m ** 2)
        return {"name": name, "phi": phi, "curv_m2": curv, "g_ms2": g_acc, "regime": regime}
    systems = [
        pt("Eot-Wash (50 um)", 1e-3, 5e-5, "UV_lab"),
        pt("Earth / LLR", 5.97e24, 3.84e8, "GR_locked"),
        pt("Mercury", M_SUN, 0.387 * AU_M, "GR_locked"),
        pt("Saturn / Cassini", M_SUN, 9.54 * AU_M, "GR_locked"),
        pt("Hulse-Taylor Pulsar", 2.8 * M_SUN, 1.95e9, "GR_locked"),
        pt("LIGO GW170817", 2.74 * M_SUN, 3.0e4, "GR_locked"),
        pt("EHT M87* Horizon", 6.5e9 * M_SUN, 1.9e13, "UV_horizon"),
        pt("Milky Way Outer Disk", 6e10 * M_SUN, 20.0 * KPC_M, "IR_DM"),
        pt("Dwarf Galaxy (SPARC)", 2e8 * M_SUN, 4.0 * KPC_M, "IR_DM"),
        pt("Hubble Horizon (DE)", (C_SI ** 3) / (2.0 * G_SI * H0_SI), C_SI / H0_SI, "IR_DE"),
    ]
    part_c = {
        "D_Mpc": 40.0, "dt_obs_s": dt_obs, "cT_minus_1_bound": 0.5 * alpha_t_bound,
        "alpha_T_bound": alpha_t_bound, "m_graviton_bound_eV": mg_bound_ev,
        "mg_grid_eV": [float(v) for v in mg_grid], "dt_mg_s": [float(v) for v in dt_mg],
        "alphaT_grid": [float(v) for v in at_grid], "dt_alphaT_s": [float(v) for v in dt_at],
    }
    return part_c, {"systems": systems}

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any], pc: Dict[str, Any], pd: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1180,
                 suptitle="Exp 14: If Einstein's GR Is Wrong, Where Can Deviations Hide? Precision Falsifiability Map",
                 subtitle="Exact PPN Orbits (Cassini/Mercury), Screening vs Donoghue 1-Loop QG, GW170817 Guillotine & Open IR/UV Windows")
    # Panel (a): Brans-Dicke / f(R) PPN Light Deflection & Precession vs Cassini
    rows = pa["brans_dicke_sweep"]
    ws = np.array([max(r["omega_bd"], 0.15) for r in rows])
    d_err = np.array([r["deflection_err"] for r in rows])
    p_err = np.array([r["precession_err"] for r in rows])
    ax0 = Axes("(a) Solar-System PPN Guillotine: Brans-Dicke & f(R)", "Brans-Dicke Coupling ω_BD (ω=0 shown at 0.15 = f(R))",
               "Fractional Deviation from GR |Δ / GR|", xlog=True, ylog=True, xlim=(0.1, 2e5), ylim=(1e-6, 1.0))
    ax0.axhline(pa["cassini_gamma_bound"] / 2.0, color="coral", dashed=True, label="Cassini Light-Bending Bound (1.15e-5)")
    ax0.axhline(1e-4, color="amber", dashed=True, label="Mercury Perihelion Bound (~1e-4)")
    ax0.plot(ws, d_err, color="cyan", marker="o", marker_size=6.5, width=4, label="Exact Null Deflection |Δθ/θ_GR − 1|")
    ax0.plot(ws, p_err, color="violet", marker="s", marker_size=6.0, width=3, label="Exact Perihelion |Δφ/φ_GR − 1|")
    ax0.note(0.03, 0.22, f"Unscreened f(R) (ω=0): 25.0% bending, 33.3% prec err!\nCassini requires ω_BD > {pa['cassini_omega_min']:.0f}\nExact GR 2PN bend err: {pa['theta_gr_rel_2pn']:.1e} | 1PN prec: {pa['prec_gr_rel_1pn']:.1e}", color="white", align="left")

    # Panel (b): Screening & QG Corrections across 58 decades (Planck UV to Galactic IR)
    rg = np.array(pb["r_grid_m"])
    ax1 = Axes("(b) Gravity Deviation |Δg/g_N| Across 58 Decades (Planck → Galactic)", "Distance r from 1 M_☉ [meters]",
               "Fractional Gravity Deviation |Δg / g_N|", xlog=True, ylog=True, xlim=(1e-35, 1e23), ylim=(1e-18, 2e3))
    ax1.legend_loc = "lower left"
    ax1.axhline(1e-8, color="coral", dashed=True, label="Saturn Ephemeris Bound (~1e-8)")
    ax1.axvline(9.54 * AU_M, color="slate", dashed=True, label="Saturn (9.54 AU)")
    ax1.plot(rg, pb["fR_unscreened"], color="rose", dashed=True, width=2, label="Unscreened f(R) (1/3)")
    ax1.plot(rg, np.maximum(pb["donoghue"], 1e-22), color="violet", width=4, label="Donoghue 1-Loop QG (41/5π)(ℓ_P/r)²")
    ax1.plot(rg, np.maximum(pb["vainshtein"], 1e-22), color="emerald", width=4, label=f"Vainshtein Screening (r_V={pb['r_vainshtein_pc']:.0f} pc)")
    ax1.plot(rg, np.maximum(pb["verlinde_naive"], 1e-22), color="amber", width=3, label="Naive Additive Verlinde √(a_M/g_N)")
    ax1.plot(rg, np.maximum(pb["rar_excess"], 1e-22), color="cyan", width=4, label="Screened RAR (exp cutoff)")
    cp = pb["checkpoints"]["saturn_9_54au"]
    ax1.note(0.50, 0.94, f"Saturn (9.54 AU): Vainshtein={cp['vainshtein']:.1e} (PASS)\nNaive Verlinde={cp['verlinde_naive']:.2e} (FAIL 1e5x) | RAR=0 (PASS)", color="emerald", align="center")

    # Panel (c): GW170817 Speed & Dispersion Guillotine
    ax2 = Axes("(c) GW170817 Multi-Messenger Guillotine (40 Mpc)", "Tensor Speed Shift |α_T| = |c_T² − 1|",
               "GW−Photon Arrival Lag Δt [seconds]", xlog=True, ylog=True, xlim=(1e-18, 1e-1), ylim=(1e-4, 1e16))
    ax2.axhline(pc["dt_obs_s"], color="coral", dashed=True, label=f"GW170817 − GRB170817A lag ({pc['dt_obs_s']} s)")
    ax2.axvline(pc["alpha_T_bound"], color="amber", dashed=True, label=f"|α_T| < {pc['alpha_T_bound']:.1e}")
    ax2.plot(pc["alphaT_grid"], pc["dt_alphaT_s"], color="cyan", width=4, label="Horndeski / Modified-GR Lag Δt = (D/2c)|α_T|")
    ax2.note(0.04, 0.88, f"GW170817 kills Horndeski G4/G5 & TeVeS:\n|c_GW/c − 1| < {pc['cT_minus_1_bound']:.2e}\n1.74s lag m_g < {pc['m_graviton_bound_eV']:.1e} eV (LIGO phase: 1.2e-23)\nEmergent GR MUST have c_GW = c in IR!", color="white", align="left")

    # Panel (d): Master Phase Diagram — Potential vs Curvature (Where Can GR Fail?)
    ax3 = Axes("(d) Where Can GR Be Wrong? (Potential Φ/c² vs Curvature K)", "Potential Φ/c² = GM / (r c²)",
               "Spacetime Curvature K = GM / (r³ c²) [m⁻²]", xlog=True, ylog=True, xlim=(1e-28, 3.0), ylim=(1e-56, 1e2))
    reg_style = {
        "GR_locked": ("emerald", "o", "GR Precision-Locked (1e-5 to 1e-15)"),
        "IR_DM": ("amber", "s", "Open IR Frontier #1: Galactic DM (g ≲ a_0)"),
        "IR_DE": ("coral", "D", "Open IR Frontier #2: Dark Energy (K ~ H_0²)"),
        "UV_horizon": ("violet", "^", "Open UV/Strong Frontier: BH Horizons"),
        "UV_lab": ("cyan", "x", "Sub-mm UV Frontier (Eot-Wash 50 μm)"),
    }
    for reg, (col, mk, lbl) in reg_style.items():
        pts = [s for s in pd["systems"] if s["regime"] == reg]
        ax3.scatter([s["phi"] for s in pts], [s["curv_m2"] for s in pts], color=col, marker=mk, marker_size=9.5, label=lbl)
    # Reference line g = a_0 = 1.2e-10 m/s^2: K = (g/c^2)^2 / Phi = (a_0/c^2)^2 / Phi
    phi_ref = np.geomspace(1e-14, 1.0, 60)
    k_a0 = ((G_DAG / (C_SI ** 2)) ** 2) / phi_ref
    ax3.plot(phi_ref, k_a0, color="amber", dashed=True, width=2, label="MOND/Verlinde Threshold g = a_0")
    ax3.note(0.03, 0.14, "GR locked across Solar System, Pulsars & LIGO.\nONLY two macroscopic windows remain wide open:\n(1) IR low-g / Hubble K (DM & DE)\n(2) Strong-field BH horizons / Planck UV", color="white", align="left")

    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_part_a(), run_part_b()
    pc, pd = run_part_c_and_d()
    make_plot(pa, pb, pc, pd)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp14_beyond_gr_precision_tests", "part_a": pa, "part_b": pb, "part_c": pc, "part_d": pd}, fh, separators=(",", ":"))
    cp = pb["checkpoints"]["saturn_9_54au"]
    print(f"Exp 14 done in {time.perf_counter()-t0:.2f}s | GR 2PN err={pa['theta_gr_rel_2pn']:.2e}, f(R) bend err={pa['fR_unscreened_deflection_err']:.4f}, Cassini omega_min={pa['cassini_omega_min']:.1f}")
    print(f"Saturn checks: Vainshtein={cp['vainshtein']:.2e}, Verlinde_naive={cp['verlinde_naive']:.2e}, RAR={cp['rar_screened']:.2e}, Donoghue={cp['donoghue_1loop']:.2e}")
    print(f"GW170817: |c_T/c-1|<{pc['cT_minus_1_bound']:.2e}, m_g<{pc['m_graviton_bound_eV']:.2e} eV")

if __name__ == "__main__":
    main()
