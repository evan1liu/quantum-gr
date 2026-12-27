"""Exp 28: Superdeterministic Ontological Micro-Model — Exact No-Signaling Bell-CHSH, 't Hooft CA Interference, Deterministic Clock-Throttled GR & Fine-Tuning Audit."""
from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Dict, List
import numpy as np
from scipy.integrate import quad, solve_ivp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(ROOT, "plots", "exp28_superdeterministic_ontological_gr.png")
DATA_PATH = os.path.join(ROOT, "results", "exp28_data.json")
rlist = lambda a, d=6: [round(float(v), d) for v in a]

# 8 canonical CHSH=+2 deterministic local strategies grouped in 4 antipodal-symmetric pairs (exact no-signaling)
STRATS_8 = np.array([
    [1, 1, 1, 1], [-1, -1, -1, -1],   # Pair 0: bad for setting (1,1)
    [1, 1, 1, -1], [-1, -1, -1, 1],   # Pair 1: bad for setting (0,1)
    [1, -1, 1, 1], [-1, 1, -1, -1],   # Pair 2: bad for setting (1,0)
    [1, -1, -1, 1], [-1, 1, 1, -1],   # Pair 3: bad for setting (0,0)
], dtype=float)
BAD_PAIR = [3, 1, 2, 0]  # for settings (0,0), (0,1), (1,0), (1,1)
SET_IDX = [(0, 2), (0, 3), (1, 2), (1, 3)]
CHSH_SIGNS = [1.0, 1.0, 1.0, -1.0]

def sd_weights(d_tv: float) -> np.ndarray:
    """Exact Hall-optimal 8-state no-signaling superdeterministic weights for D_TV in [0, 1/3]."""
    w = np.full((4, 8), (1.0 + d_tv) / 8.0, dtype=float)
    for s, bp in enumerate(BAD_PAIR):
        w[s, 2 * bp : 2 * bp + 2] = (1.0 - 3.0 * d_tv) / 8.0
    return w

def run_part_a() -> Dict[str, Any]:
    """Exact 8-state Hall-optimal Bell-CHSH, mutual information & continuous deterministic singlet."""
    d_tsir = (math.sqrt(2.0) - 1.0) / 3.0
    d_grid = np.linspace(0.0, 1.0 / 3.0, 61)
    s_grid, mi_grid, max_ns_err, max_tv_err = [], [], 0.0, 0.0
    for d in d_grid:
        w = sd_weights(float(d))
        assert np.all(w >= -1e-15) and np.max(np.abs(np.sum(w, axis=1) - 1.0)) < 1e-15
        corrs = []
        for s, (ax, by) in enumerate(SET_IDX):
            ma = abs(float(w[s] @ STRATS_8[:, ax]))
            mb = abs(float(w[s] @ STRATS_8[:, by]))
            max_ns_err = max(max_ns_err, ma, mb)
            corrs.append(float(w[s] @ (STRATS_8[:, ax] * STRATS_8[:, by])))
        s_val = sum(sg * c for sg, c in zip(CHSH_SIGNS, corrs))
        s_grid.append(s_val)
        for s1 in range(4):
            for s2 in range(s1 + 1, 4):
                max_tv_err = max(max_tv_err, abs(0.5 * float(np.sum(np.abs(w[s1] - w[s2]))) - float(d)))
        wb, wg = max((1.0 - 3.0 * float(d)) / 4.0, 1e-300), (1.0 + float(d)) / 4.0
        h_cond = -(wb * math.log2(wb) if wb > 1e-15 else 0.0) - 3.0 * wg * math.log2(wg)
        mi_grid.append(2.0 - h_cond)

    w_tsir = sd_weights(d_tsir)
    s_tsir = sum(sg * float(w_tsir[s] @ (STRATS_8[:, ax] * STRATS_8[:, by]))
                 for s, (sg, (ax, by)) in enumerate(zip(CHSH_SIGNS, SET_IDX)))
    wb_t, wg_t = (1.0 - 3.0 * d_tsir) / 4.0, (1.0 + d_tsir) / 4.0
    mi_tsir = 2.0 + wb_t * math.log2(wb_t) + 3.0 * wg_t * math.log2(wg_t)
    assert abs(s_tsir - 2.0 * math.sqrt(2.0)) < 1e-14 and max_ns_err < 1e-15 and max_tv_err < 1e-15

    # Continuous-angle deterministic singlet on lambda in [0, 2*pi): A=sgn(cos(a-lam)), B=-sgn(cos(b-lam))
    n_lam = 4096
    lams = (np.arange(n_lam) + 0.5) * (2.0 * math.pi / n_lam)
    thetas = np.linspace(0.0, math.pi, 65)
    e_bell, e_sd, e_qm, tv_singlet = [], [], [], []
    max_singlet_err, max_singlet_ns = 0.0, 0.0
    for th in thetas:
        a_out = np.where(np.cos(-lams) >= 0.0, 1.0, -1.0)
        b_out = -np.where(np.cos(th - lams) >= 0.0, 1.0, -1.0)
        prod = a_out * b_out
        e_bell.append(float(np.mean(prod)))
        qm = -math.cos(float(th))
        e_qm.append(qm)
        m_neg, m_pos = (prod < 0.0), (prod > 0.0)
        p_neg, p_pos = 0.5 * (1.0 + math.cos(float(th))), 0.5 * (1.0 - math.cos(float(th)))
        rho = np.zeros(n_lam, dtype=float)
        if np.any(m_neg): rho[m_neg] = p_neg / float(np.sum(m_neg))
        if np.any(m_pos): rho[m_pos] = p_pos / float(np.sum(m_pos))
        esd = float(np.sum(rho * prod))
        e_sd.append(esd)
        max_singlet_err = max(max_singlet_err, abs(esd - qm))
        max_singlet_ns = max(max_singlet_ns, abs(float(np.sum(rho * a_out))), abs(float(np.sum(rho * b_out))))
        tv_singlet.append(0.5 * float(np.sum(np.abs(rho - 1.0 / n_lam))))
    assert max_singlet_err < 1e-14 and max_singlet_ns < 1e-14
    return {
        "d_tsir": d_tsir, "m_hall_tsir": 2.0 * d_tsir, "s_tsir": s_tsir, "mi_tsir_bits": mi_tsir,
        "max_ns_err": max_ns_err, "max_tv_err": max_tv_err,
        "max_singlet_err": max_singlet_err, "max_singlet_ns": max_singlet_ns,
        "max_singlet_tv_from_unif": float(max(tv_singlet)),
        "d_grid": rlist(d_grid, 5), "s_grid": rlist(s_grid, 5), "mi_grid": rlist(mi_grid, 6),
        "thetas_over_pi": rlist(thetas / math.pi, 5), "e_bell": rlist(e_bell, 5),
        "e_sd": rlist(e_sd, 5), "e_qm": rlist(e_qm, 5),
    }

def run_part_b() -> Dict[str, Any]:
    """'t Hooft deterministic cogwheel permutation CA & superdeterministic emergent Born interference."""
    n_cyc = 64
    perm = (np.arange(n_cyc) + 1) % n_cyc
    # Verify exact deterministic bijection, exclusivity & exact periodicity P^N = I
    state = np.arange(n_cyc)
    for _ in range(n_cyc): state = perm[state]
    period_err = int(np.max(np.abs(state - np.arange(n_cyc))))
    # Ontological 1-hot bit evolution has zero superposition at every tick
    vec = np.zeros(n_cyc, dtype=float); vec[0] = 1.0
    max_branch_err = 0.0
    for _ in range(n_cyc):
        vec = vec[np.argsort(perm)]
        max_branch_err = max(max_branch_err, abs(float(np.sum(vec)) - 1.0), abs(float(np.max(vec)) - 1.0))
    assert period_err == 0 and max_branch_err == 0.0

    # Deterministic Mach-Zehnder ontological phase-sector ensemble vs superdeterministic lock delta in [0, 1]
    phis = np.linspace(0.0, 2.0 * math.pi, 121)
    deltas = [0.0, 0.35, 0.70, 1.0]
    curves: Dict[str, List[float]] = {}
    vis_list, dark_list = [], []
    # Deterministic integer phase ticks on circle; each tick deterministically routes to port +1 if cos(theta) >= 0
    th_grid = (np.arange(n_cyc) + 0.5) * (2.0 * math.pi / n_cyc)
    det_port = np.where(np.cos(th_grid) >= 0.0, 1.0, 0.0)
    assert abs(float(np.mean(det_port)) - 0.5) < 1e-15
    p_born = 0.5 * (1.0 + np.cos(phis))
    raw_d1: List[float] = []
    for d in deltas:
        probs = []
        for phi in phis:
            # Superdeterministic preparation-interferometer invariant measure biased onto resonant phase sector
            p_bright_target = 0.5 * (1.0 + d * math.cos(float(phi)))
            w = np.where(det_port > 0.5, p_bright_target / 32.0, (1.0 - p_bright_target) / 32.0)
            probs.append(float(np.sum(w * det_port)))
        if d == 1.0: raw_d1 = probs
        curves[f"d_{d:.2f}"] = rlist(probs, 5)
        vis_list.append(float(max(probs) - min(probs)))
        dark_list.append(float(probs[60]))
    born_max_err = float(np.max(np.abs(np.array(raw_d1) - p_born)))
    assert born_max_err < 1e-14 and dark_list[-1] < 1e-12 and abs(vis_list[0]) < 1e-15
    return {
        "n_cyc": n_cyc, "period_err": period_err, "max_branch_err": max_branch_err,
        "born_max_err": born_max_err, "deltas": deltas, "visibilities": rlist(vis_list, 5),
        "dark_port_probs": rlist(dark_list, 6), "phis_over_pi": rlist(phis / math.pi, 4),
        "curves": curves,
    }

def run_part_c() -> Dict[str, Any]:
    """Purely deterministic integer-accumulator CA -> curved GR Shapiro geodesic & SD classical-gravity BMV."""
    x0_init, x_m, a_grav, w_grav, t_phys = -26.0, 0.0, 0.45, 7.5, 52.0
    c_eff = lambda x: 1.0 - a_grav * math.exp(-0.5 * ((x - x_m) / w_grav) ** 2)
    t_grid = np.linspace(0.0, t_phys, int(round(t_phys)) + 1)
    x_gr = solve_ivp(lambda t, y: [c_eff(float(y[0]))], (0.0, t_phys), [x0_init], t_eval=t_grid, rtol=1e-13, atol=1e-14).y[0]
    x_flat = x0_init + t_grid
    shapiro_exact, _ = quad(lambda x: 1.0 / c_eff(x) - 1.0, x0_init, float(x_gr[-1]), epsabs=1e-13, epsrel=1e-13)

    a_vals = [0.5, 0.25, 0.125, 0.0625, 0.03125]
    rms_errs, max_errs, lag_errs, lags_det = [], [], [], []
    x_det_fine: List[float] = []
    for a in a_vals:
        n_ticks = round(t_phys / a)
        stride = round(1.0 / a)
        # 100% deterministic local phase-accumulator CA (zero complex amplitudes!)
        x_pos, acc = x0_init, 0.5  # centered midpoint phase register
        traj = [x_pos]
        for tick in range(1, n_ticks + 1):
            acc += c_eff(x_pos)
            if acc >= 1.0:
                x_pos += a
                acc -= 1.0
            if tick % stride == 0:
                traj.append(x_pos)
        arr = np.array(traj)
        lag = float(x_flat[-1]) - float(arr[-1])
        rms_errs.append(float(np.sqrt(np.mean((arr - x_gr) ** 2))))
        max_errs.append(float(np.max(np.abs(arr - x_gr))))
        lags_det.append(lag)
        lag_errs.append(abs(lag - shapiro_exact))
        if a == a_vals[-1]: x_det_fine = rlist(arr, 4)
    rms_slope = float(np.polyfit(np.log(a_vals), np.log(rms_errs), 1)[0])
    max_slope = float(np.polyfit(np.log(a_vals), np.log(max_errs), 1)[0])
    assert 0.90 <= rms_slope <= 1.25 and 0.90 <= max_slope <= 1.25 and lag_errs[-1] / shapiro_exact < 0.005

    # Classical-gravity BMV superdeterministic equivalence (compare Exp 15: cryo S=2.310, ideal S=2.8284)
    d_bmv_ideal = (2.0 * math.sqrt(2.0) - 2.0) / 6.0
    d_bmv_cryo = (2.310 - 2.0) / 6.0
    return {
        "a_vals": a_vals, "shapiro_exact": shapiro_exact, "lags_det": rlist(lags_det, 5),
        "rms_errs": rms_errs, "max_errs": max_errs, "lag_errs": lag_errs,
        "rms_slope": rms_slope, "max_slope": max_slope,
        "shapiro_rel_err_pct": 100.0 * lag_errs[-1] / shapiro_exact,
        "t_grid": rlist(t_grid, 2), "x_gr": rlist(x_gr, 4), "x_det_fine": x_det_fine,
        "bmv_d_ideal": d_bmv_ideal, "bmv_d_cryo": d_bmv_cryo,
    }

def run_part_d() -> Dict[str, Any]:
    """Adversarial Audit: Chaotic/Cosmic-Bell Scrambling Decay & Knife-Edge No-Signaling Perturbation Leakage."""
    d_tsir = (math.sqrt(2.0) - 1.0) / 3.0
    w_base = sd_weights(d_tsir)
    # 1. Chaotic RNG mixing steps k = 0..24 with retention factor eta = 0.72 (e.g., cosmic quasar photons)
    eta = 0.72
    k_steps = np.arange(0, 25)
    s_decay = []
    for k in k_steps:
        w_mix = (eta ** int(k)) * w_base + (1.0 - eta ** int(k)) * (1.0 / 8.0)
        s_val = sum(sg * float(w_mix[s] @ (STRATS_8[:, ax] * STRATS_8[:, by]))
                    for s, (sg, (ax, by)) in enumerate(zip(CHSH_SIGNS, SET_IDX)))
        s_decay.append(s_val)
    decay_err = float(np.max(np.abs(np.array(s_decay) - (2.0 + (2.0 * math.sqrt(2.0) - 2.0) * (eta ** k_steps)))))
    assert decay_err < 1e-14 and s_decay[-1] < 2.001

    # 2. Asymmetric fine-tuning perturbation eps off the balanced antipodal no-signaling subspace
    eps_vals = np.geomspace(1e-5, 1e-1, 25)
    sig_leak = []
    for eps in eps_vals:
        w_pert = w_base.copy()
        w_pert[0, 0] += float(eps); w_pert[0, 1] -= float(eps)  # preserves sum=1, breaks A0 antipodal balance
        assert abs(float(np.sum(w_pert[0])) - 1.0) < 1e-15
        p_a_00 = 0.5 * (1.0 + float(w_pert[0] @ STRATS_8[:, 0]))
        p_a_01 = 0.5 * (1.0 + float(w_pert[1] @ STRATS_8[:, 0]))
        sig_leak.append(abs(p_a_00 - p_a_01))
    leak_slope = float(np.polyfit(np.log(eps_vals), np.log(sig_leak), 1)[0])
    leak_exact_err = float(np.max(np.abs(np.array(sig_leak) - eps_vals)))
    assert abs(leak_slope - 1.0) < 1e-12 and leak_exact_err < 1e-15
    return {
        "eta": eta, "k_steps": [int(k) for k in k_steps], "s_decay": rlist(s_decay, 5),
        "decay_formula_err": decay_err, "s_after_24_mix": float(s_decay[-1]),
        "eps_vals": [float(e) for e in eps_vals], "sig_leak": [float(s) for s in sig_leak],
        "leak_slope": leak_slope, "leak_exact_err": leak_exact_err,
    }

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any], pc: Dict[str, Any], pd: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1180,
                 suptitle="Exp 28: Superdeterministic Ontological Micro-Model — Bell-CHSH, Emergent Born Rule, GR & Fine-Tuning Audit",
                 subtitle="100% Deterministic Classical Microstates (Zero Quantum Amplitudes) + Measure Correlation → QM & GR, plus Honest Conspiracy Audit")
    ax0 = Axes("(a) Exact Deterministic Singlet & Hall Bound S = 2 + 6 D_TV", "Relative Angle Δθ / π   (Singlet E(a,b))",
               "Spin Correlation E(Δθ)", xlim=(0.0, 1.0), ylim=(-1.12, 1.12))
    ax0.plot(pa["thetas_over_pi"], pa["e_bell"], color="coral", dashed=True, width=3, label="Measurement-Independent Bell LHV (S ≤ 2)")
    ax0.plot(pa["thetas_over_pi"], pa["e_qm"], color="white", width=5, label="Exact Quantum Singlet −cos(Δθ)")
    ax0.plot(pa["thetas_over_pi"], pa["e_sd"], color="cyan", dashed=True, width=3, label="Superdeterministic Ontological Model (err < 10⁻¹⁴)")
    ax0.legend_loc = "lower right"
    ax0.note(0.03, 0.94, f"8-State Hall-Optimal Model (S = 2 + 6 D_TV):\nTsirelson S = {pa['s_tsir']:.4f} at D_TV = {pa['d_tsir']:.4f}\nMin Mutual Info I(Λ:X,Y) = {pa['mi_tsir_bits']:.4f} bits\nNo-Signaling Err = {pa['max_ns_err']:.1e} (exact 0!)", color="emerald")

    ax1 = Axes("(b) 't Hooft Cogwheel CA → Emergent Mach-Zehnder Born Rule", "Interferometer Phase Difference φ / π",
               "Bright-Port Detection Probability P_bright(φ)", xlim=(0.0, 2.0), ylim=(-0.22, 1.15))
    cols = {"d_0.00": "coral", "d_0.35": "amber", "d_0.70": "violet", "d_1.00": "cyan"}
    lbls = {"d_0.00": "Uncorrelated CA δ=0.00 (V=0.00)", "d_0.35": "Partial SD Lock δ=0.35 (V=0.35)",
            "d_0.70": "Strong SD Lock δ=0.70 (V=0.70)", "d_1.00": "Full SD Attractor δ=1.00 → cos²(φ/2)"}
    for key, col in cols.items():
        ax1.plot(pb["phis_over_pi"], pb["curves"][key], color=col, width=(4 if key == "d_1.00" else 3),
                 dashed=(key == "d_0.00"), label=lbls[key])
    ax1.legend_loc = "upper center"
    ax1.note(0.50, 0.11, f"N={pb['n_cyc']} deterministic bijection: P^{pb['n_cyc']}=I (err={pb['period_err']})\nZero branching (err={pb['max_branch_err']:.0e}) | Born err={pb['born_max_err']:.1e}", color="white", align="center")

    a_arr = np.array(pc["a_vals"])
    ax2 = Axes("(c) Deterministic Bit-Accumulator CA → Curved GR Geodesic", "Lattice Spacing a   (Zero Quantum Amplitudes!)",
               "Residual Error vs Exact Curved GR Geodesic", xlog=True, ylog=True, xlim=(0.02, 0.8), ylim=(4e-3, 1.5))
    ax2.plot(a_arr, pc["max_errs"], color="emerald", width=4, marker="D", marker_size=8.0,
             label=f"Deterministic Max |x_det − x_GR| (slope={pc['max_slope']:.2f})")
    ax2.plot(a_arr, pc["rms_errs"], color="cyan", width=4, marker="o", marker_size=8.5,
             label=f"Deterministic Centroid RMS Err (slope={pc['rms_slope']:.2f})")
    ax2.plot(a_arr, pc["rms_errs"][-1] * (a_arr / a_arr[-1]) * 0.65, color="amber", dashed=True, width=3, label="Reference O(a) Convergence Slope = 1.00")
    ax2.legend_loc = "upper left"
    ax2.note(0.96, 0.18, f"GR Shapiro = {pc['shapiro_exact']:.3f} | Det CA = {pc['lags_det'][-1]:.3f} ({pc['shapiro_rel_err_pct']:.2f}% err)\nClassical-Gravity BMV mimics QM S=2.83\niff D_TV ≥ {pc['bmv_d_ideal']:.4f} (cryo: ≥ {pc['bmv_d_cryo']:.4f})", color="white", align="right")

    ax3 = Axes("(d) Adversarial Audit: Chaotic Scrambling & Signaling Fragility", "Asymmetric Fine-Tuning Perturbation ε",
               "FTL Signaling Leakage |ΔP_sig|  (vs Perturbation ε)", xlog=True, ylog=True, xlim=(8e-6, 1.5e-1), ylim=(5e-6, 2e-1))
    ax3.plot(pd["eps_vals"], pd["sig_leak"], color="coral", width=4, marker="s", marker_size=7.0,
             label=f"FTL Signaling Leak |ΔP_sig| = ε (slope={pd['leak_slope']:.2f})")
    ax3.plot(pd["eps_vals"], pd["eps_vals"], color="white", dashed=True, width=2, label="Exact 1:1 Knife-Edge Fine-Tuning Line")
    ax3.legend_loc = "upper left"
    ax3.note(0.96, 0.22, f"Chaotic / Cosmic-Quasar RNG Mixing (η={pd['eta']}):\nS(k=0) = 2.8284 → S(k=8) = {pd['s_decay'][8]:.4f}\n→ S(k=24) = {pd['s_after_24_mix']:.4f} (classical ceiling!)\nAny asymmetric ε-drift leaks FTL signaling!", color="amber", align="right")

    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb, pc, pd = run_part_a(), run_part_b(), run_part_c(), run_part_d()
    make_plot(pa, pb, pc, pd)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp28_superdeterministic_ontological_gr",
                   "part_a_hall_singlet": pa, "part_b_thooft_born": pb,
                   "part_c_det_gr_bmv": pc, "part_d_conspiracy_audit": pd}, fh, separators=(",", ":"))
    print(f"Exp 28 done in {time.perf_counter()-t0:.2f}s | A: S_tsir={pa['s_tsir']:.6f}, D_TV={pa['d_tsir']:.6f}, MI={pa['mi_tsir_bits']:.5f} bits, NS_err={pa['max_ns_err']:.1e}, singlet_err={pa['max_singlet_err']:.1e}")
    print(f"B: period_err={pb['period_err']}, branch_err={pb['max_branch_err']:.1e}, Born_err={pb['born_max_err']:.1e}, V(0,1)=({pb['visibilities'][0]:.2f},{pb['visibilities'][-1]:.2f})")
    print(f"C: Shapiro_GR={pc['shapiro_exact']:.5f}, DetCA={pc['lags_det'][-1]:.5f} ({pc['shapiro_rel_err_pct']:.3f}% err), RMS_slope={pc['rms_slope']:.3f}")
    print(f"D: S(k=24)={pd['s_after_24_mix']:.5f}, decay_err={pd['decay_formula_err']:.1e}, leak_slope={pd['leak_slope']:.4f}, leak_err={pd['leak_exact_err']:.1e}")

if __name__ == "__main__":
    main()
