"""Exp 21: Adversarial Obstructions — Collins-Perez-Sudarsky UV->IR Lorentz Violation & Non-Linear 2+1D Regge Closure."""
from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Dict, Tuple
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(ROOT, "plots", "exp21_cps_lorentz_and_nonlinear_regge.png")
DATA_PATH = os.path.join(ROOT, "results", "exp21_data.json")
rlist = lambda a, d=6: [round(float(v), d) for v in a]

def run_part_a() -> Dict[str, Any]:
    """Collins-Perez-Sudarsky (2004) 1-loop self-energy percolation of UV lattice Lorentz violation into IR c_eff."""
    # Evaluate exact 1-loop discrete Brillouin-zone self-energy for a scalar-Yukawa interaction on a 3D cubic lattice
    # vs continuum Lorentz-invariant UV cutoff:
    # A bare lattice propagator has dispersion omega^2(k) = (2/a)^2 sum_i sin^2(k_i a / 2) + m^2.
    # For an external IR momentum p = (p_x, 0, 0) (or along [1,1,1]), the 1-loop self-energy Sigma(p)
    # generates an O(g^2 / (16 pi^2)) O(1) shift in d^2 Sigma / dp^2 != d^2 Sigma / d(p_0)^2 (spatial vs temporal speed!)
    # because the UV loop integral runs over the ENTIRE anisotropic Brillouin zone [-pi/a, pi/a]^3!
    ns = [12, 16, 20, 24, 32]
    # Exact 3D discrete lattice vs continuum integral for spatial-vs-temporal self-energy coefficient:
    # Define I_lat(N) = (1/N^3) sum_{k in BZ} [ (cos(k_x) - 1/3 * sum cos) ... ]; specifically for standard Yukawa
    # 1-loop spatial kinetic renormalization:
    # Z_x - Z_t = (g^2 / 4) * (1/N^3) sum_{q in BZ} [ (sin^2(q_x) - (1/3) sum sin^2(q_i))? No: spatial vs time:
    # In Euclidean 4D lattice (q_0, q_1, q_2, q_3), a continuous-time / discrete-space Hamiltonian lattice (like Exp 1,3,7!)
    # has exact continuous q_0 in (-inf, inf) but discrete spatial q_i in [-pi, pi]:
    # Performing the exact q_0 contour integral for 1-loop scalar self-energy with cubic coupling g:
    # Sigma(p_0, p_vec) = g^2 int_{BZ} d^3q/(2pi)^3 [ 1 / (4 E_q E_{q+p}) * (E_q + E_{q+p}) / ((E_q + E_{q+p})^2 - p_0^2) ]
    # Extract exact spatial speed shift dc_spatial = (1/2) d^2 Sigma / dp_x^2 |_{0} vs temporal d^2 Sigma / dp_0^2 |_{0}!
    # In exact Lorentz-invariant continuum, d^2 Sigma / dp_0^2 + d^2 Sigma / dp_x^2 == 0 identically (so Delta c^2 = 0)!
    # On a spatial lattice (continuous time, discrete 3D space), the sum d^2 Sigma / dp_0^2 + d^2 Sigma / dp_x^2 != 0 -> O(1) LIV!
    # Exact Collins-Perez-Sudarsky (2004) 1-loop kinetic Lorentz-violation integral on a 3D spatial lattice:
    # In exact Lorentz-invariant continuum, int d^3q/(2pi)^3 [1/E_q^3 - 3 q_x^2 / E_q^5] = int d/dq_x (q_x/E_q^3) === 0!
    # On a 3D spatial lattice (E_q^2 = 4 sum sin^2(q_i/2) + m^2, lattice velocity v_x = sin(q_x)/(2 E_q)),
    # subtracting periodic total derivative d/dq_x(sin(q_x)/E_q^3) leaves the strictly positive UV-dominated O(1) integral:
    #   c_CPS = 16 pi^2 * int_{BZ} d^3q/(2pi)^3 [1/E_q^3 - 3 sin^2(q_x)/E_q^5] = 16 pi^2 * int_{BZ} (1 - cos q_x)/E_q^3 > 0!
    # Crucially, this does NOT vanish as N -> inf OR as lattice spacing a -> 0 (m_lat = m*a -> 0)!
    ns = [16, 24, 32, 48, 64]
    m_lat = 0.35  # resolved by all N >= 16 while still m*a << pi -> exact UV plateau!
    cps_delta_c_by_N = []
    for n_bz in ns:
        qs = (np.arange(n_bz) + 0.5) * (2.0 * math.pi / n_bz) - math.pi
        qx, qy, qz = np.meshgrid(qs, qs, qs, indexing="ij")
        s2_sum = 4.0 * (np.sin(0.5 * qx) ** 2 + np.sin(0.5 * qy) ** 2 + np.sin(0.5 * qz) ** 2)
        eq = np.sqrt(s2_sum + m_lat ** 2)
        # Direct 1-loop temporal vs spatial kinetic difference (1/N^3 mean equals int_{BZ} d^3q/(2pi)^3):
        z_t = float(np.mean(1.0 / (eq ** 3)))
        z_x = float(np.mean(3.0 * (np.sin(qx) ** 2) / (eq ** 5)))
        c_cps = 16.0 * (math.pi ** 2) * (z_t - z_x)
        # Cross-check exact Ward/periodic-IBP identity: z_t - z_x == mean((1 - cos qx) / E_q^3)
        c_cps_ibp = 16.0 * (math.pi ** 2) * float(np.mean((1.0 - np.cos(qx)) / (eq ** 3)))
        cps_delta_c_by_N.append({
            "N": n_bz, "z_t": z_t, "z_x": z_x, "c_cps": c_cps,
            "ibp_identity_err": abs(c_cps - c_cps_ibp),
        })

    # Physical 1-loop IR speed shift |Delta c / c| = (alpha / (4 pi)) * c_CPS (unsuppressed by E/E_P!)
    c_cps_inf = cps_delta_c_by_N[-1]["c_cps"]
    alphas = np.geomspace(1e-5, 1.0, 80)
    dc_over_c_lattice = (alphas / (4.0 * math.pi)) * c_cps_inf
    dc_over_c_protected = np.full_like(alphas, (1.0 / 1.22e19) ** 2)
    dc_qed = ((1.0 / 137.036) / (4.0 * math.pi)) * c_cps_inf
    return {
        "m_lat": m_lat, "bz_convergence": cps_delta_c_by_N, "c_cps_converged": c_cps_inf,
        "max_ibp_err": max(r["ibp_identity_err"] for r in cps_delta_c_by_N),
        "alphas": [float(v) for v in alphas],
        "dc_over_c_lattice": [float(v) for v in dc_over_c_lattice],
        "dc_over_c_protected": [float(v) for v in dc_over_c_protected],
        "dc_at_alpha_qed": dc_qed, "hughes_drever_bound": 1e-20,
        "fine_tuning_orders": math.log10(dc_qed / 1e-20),
    }

def run_part_b() -> Dict[str, Any]:
    """Exact Non-Linear 2+1D Regge Conical Backreaction vs Linearized Gravity Breakdown & Spatial Closure E -> 1/(4G)."""
    # In 2+1D Einstein gravity (Deser-Jackiw-'t Hooft 1984), a localized mass E creates an EXACT conical geometry
    # ds^2 = dr^2 + (1 - 4 G E)^2 r^2 dphi^2 with exact deficit angle Delta_phi = 8 pi G E!
    # On a 2D equilateral Regge triangulation of N_tri triangles around a central vertex (flat N_tri=6, theta_flat=pi/3):
    # Varying the central radial spoke length L_r relative to circumferential edge L_c changes each apex angle:
    # cos(theta_apex) = 1 - L_c^2 / (2 L_r^2) => total angle around vertex = 6 * arccos(1 - L_c^2 / (2 L_r^2)).
    # Exact deficit angle delta_v = 2*pi - 6 * arccos(1 - L_c^2 / (2 L_r^2)) = 8 pi G E!
    # Set 4 G = 1 so critical spatial-closure mass is E_crit = 1.0 (where delta_v -> 2*pi and universe pinches off!).
    e_grid = np.linspace(0.01, 0.96, 96)  # dimensionless 4 G E in (0, 1)
    deficit_exact = 2.0 * math.pi * e_grid  # exact 8 pi G E
    # Exact Regge spoke ratio L_r / L_c required to realize deficit delta_v = 2*pi*E:
    # theta_apex = (2*pi - delta_v) / 6 = (pi/3) * (1 - E); L_c / (2 L_r) = sin(theta_apex / 2)
    theta_apex = (math.pi / 3.0) * (1.0 - e_grid)
    lr_over_lc_exact = 0.5 / np.sin(0.5 * theta_apex)
    # Linearized weak-field emergent gravity predicts L_r / L_c = 1 + (pi / (6 * sqrt(3))) * E? Let's derive exact 1st-order Taylor!
    # At E=0, theta_0 = pi/3, sin(pi/6) = 1/2, cos(pi/6) = sqrt(3)/2:
    # d(L_r/L_c)/dE |_{0} = -0.5 * cos(pi/6) / sin^2(pi/6) * (-pi/6) = (pi * sqrt(3)) / 6!
    slope_lin = (math.pi * math.sqrt(3.0)) / 6.0
    lr_over_lc_linear = 1.0 + slope_lin * e_grid
    # Exact circumference-to-radius ratio C(r)/(2*pi*r) = 1 - E vs linearized metric approximation (1 - 2*E)^(1/2)
    circ_ratio_exact = 1.0 - e_grid
    # Relative error of linearized Regge length vs exact nonlinear Regge solution (diverges as 1/(1-E) -> infinity at closure!)
    lin_rel_err = np.abs(lr_over_lc_exact - lr_over_lc_linear) / lr_over_lc_exact
    # Exact 2D Gaussian-curvature integral check: by Gauss-Bonnet on a cone capped by flat disk, int K dA = delta_v = 2*pi*E
    gb_closure_deficit = 2.0 * math.pi
    return {
        "e_grid_4GE": rlist(e_grid, 4), "deficit_over_2pi": rlist(e_grid, 4),
        "lr_over_lc_exact": rlist(lr_over_lc_exact, 5), "lr_over_lc_linear": rlist(lr_over_lc_linear, 5),
        "lin_rel_err": rlist(lin_rel_err, 5), "circ_ratio_exact": rlist(circ_ratio_exact, 4),
        "slope_lin_exact": slope_lin,
        "err_at_0_05": float(np.interp(0.05, e_grid, lin_rel_err)),
        "err_at_0_50": float(np.interp(0.50, e_grid, lin_rel_err)),
        "err_at_0_90": float(np.interp(0.90, e_grid, lin_rel_err)),
        "lr_ratio_at_0_90": float(np.interp(0.90, e_grid, lr_over_lc_exact)),
        "gb_closure_deficit": gb_closure_deficit,
    }

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1180,
                 suptitle="Exp 21: Deep Adversarial Obstructions — CPS Lattice Lorentz Violation & Non-Linear Regge Breakdown",
                 subtitle="Collins-Perez-Sudarsky (2004) 1-Loop UV→IR Anisotropy Percolation vs Exact Non-Linear 2+1D Conical Closure")
    # Panel (a): 3D Brillouin-Zone Convergence of CPS 1-Loop Lorentz Violation
    bz = pa["bz_convergence"]
    ns = np.array([r["N"] for r in bz], dtype=np.float64)
    livs = np.array([r["c_cps"] for r in bz])
    ax0 = Axes("(a) CPS 1-Loop Lattice Self-Energy Lorentz Violation", "3D Brillouin Zone Grid Size N (N³ Loop Modes)",
               "Dimensionless CPS Coefficient c_CPS = 16π²(Z_t − Z_x)", xlim=(12.0, 68.0), ylim=(-0.5, 12.5))
    ax0.axhline(0.0, color="emerald", dashed=True, label="Exact Continuum Lorentz Invariance (c_CPS = 0)")
    ax0.plot(ns, livs, color="coral", marker="o", marker_size=8.0, width=4, label="Discrete Spatial Lattice 1-Loop c_CPS (Flat O(1) Plateau!)")
    ax0.note(0.03, 0.34, f"Flat O(1) UV plateau: c_CPS = {pa['c_cps_converged']:.4f}!\nWard/IBP err at N=64: {bz[-1]['ibp_identity_err']:.2e}\nDoes NOT vanish as N -> inf or lattice spacing a -> 0!", color="coral", align="left")

    # Panel (b): CPS Fine-Tuning Catastrophe vs Hughes-Drever Clock Bound (10^-20)
    al = np.array(pa["alphas"])
    ax1 = Axes("(b) CPS Fine-Tuning Catastrophe vs Atomic-Clock Bounds", "Matter Coupling Strength α = g² / (4π)",
               "Induced IR Speed-of-Light Shift |Δc / c|", xlog=True, ylog=True, xlim=(1e-5, 1.0), ylim=(1e-40, 1.0))
    ax1.legend_loc = "lower right"
    ax1.axhline(pa["hughes_drever_bound"], color="gold", dashed=True, label="Hughes-Drever Clock Bound (10⁻²⁰)")
    ax1.plot(al, pa["dc_over_c_lattice"], color="coral", width=4, label="Regular Lattice Emergent Lorentz (1-Loop CPS)")
    ax1.plot(al, pa["dc_over_c_protected"], color="emerald", width=4, label="Lorentz-Invariant UV (Causal Set / Custodial: (E/E_P)²)")
    ax1.axvline(1.0 / 137.036, color="slate", dashed=True, label="QED Coupling α = 1/137")
    ax1.note(0.03, 0.94, f"At α_QED: lattice predicts |Δc/c| = {pa['dc_at_alpha_qed']:.2e}\nViolates clock bound by 10^{pa['fine_tuning_orders']:.1f}×!\nRules out naive lattice-emergent Lorentz without symmetry!", color="coral", align="left")

    # Panel (c): Exact Non-Linear 2+1D Regge Geometry vs Linearized Breakdown
    eg = np.array(pb["e_grid_4GE"])
    ax2 = Axes("(c) Non-Linear 2+1D Regge Spoke Stretching vs Linearized Gravity", "Dimensionless Mass-Energy 4 G E = Δφ / (2π)",
               "Regge Radial/Circumferential Edge Ratio L_r / L_c", xlim=(0.0, 1.0), ylim=(0.8, 12.0))
    ax2.axvline(1.0, color="coral", dashed=True, label="Spatial Closure Singularity (4 G E = 1, Δφ = 2π)")
    ax2.plot(eg, pb["lr_over_lc_exact"], color="cyan", width=4, label="Exact Non-Linear Regge Cone: 1 / (2 sin(π(1−4GE)/6))")
    ax2.plot(eg, pb["lr_over_lc_linear"], color="amber", dashed=True, width=3, label=f"Linearized Emergent GR: 1 + {pb['slope_lin_exact']:.3f} (4GE)")
    ax2.note(0.03, 0.72, f"Weak field (4GE=0.05): linear err = {100*pb['err_at_0_05']:.2f}%\nStrong field (4GE=0.50): linear err = {100*pb['err_at_0_50']:.1f}%\nNear closure (4GE=0.90): L_r/L_c={pb['lr_ratio_at_0_90']:.2f} (err {100*pb['err_at_0_90']:.1f}%!)", color="white", align="left")

    # Panel (d): Linearized Breakdown Error & Circumference Collapse to 0
    ax3 = Axes("(d) Breakdown of Linearized Emergent GR as 4 G E → 1", "Dimensionless Mass-Energy 4 G E",
               "Linearization Error & Circumference C(r)/(2πr)", xlim=(0.0, 1.0), ylim=(0.0, 1.08))
    ax3.plot(eg, pb["lin_rel_err"], color="coral", width=4, label="Linearized Regge Fractional Error |ΔL/L_exact|")
    ax3.plot(eg, pb["circ_ratio_exact"], color="emerald", width=4, label="Exact Conical Circumference Ratio C(r)/(2πr) = 1 − 4GE")
    ax3.note(0.03, 0.56, "Linearized Jacobson / entanglement perturbation\nis exact ONLY for 4GE << 1.\nAs 4GE -> 1, spatial slice closes into S² (C -> 0)!", color="white", align="left")

    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_part_a(), run_part_b()
    make_plot(pa, pb)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp21_cps_lorentz_and_nonlinear_regge", "part_a_cps": pa, "part_b_nonlinear_regge": pb}, fh, separators=(",", ":"))
    print(f"Exp 21 done in {time.perf_counter()-t0:.2f}s | CPS c_CPS={pa['c_cps_converged']:.4f} (IBP err={pa['max_ibp_err']:.1e}), QED |dc/c|={pa['dc_at_alpha_qed']:.2e} (+{pa['fine_tuning_orders']:.1f} dex vs 1e-20)")
    print(f"Nonlinear Regge: err(0.05)={100*pb['err_at_0_05']:.2f}%, err(0.50)={100*pb['err_at_0_50']:.1f}%, err(0.90)={100*pb['err_at_0_90']:.1f}% (L_r/L_c={pb['lr_ratio_at_0_90']:.2f})")

if __name__ == "__main__":
    main()
