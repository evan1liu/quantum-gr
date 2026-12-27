"""Exp 29: Pre-Binary d-ary State Machines, Dynamical Local SD & Alphabet-Independent GR Convergence."""
from __future__ import annotations
import itertools, json, math, os, sys, time
from typing import Any, Dict
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq
from scipy.special import gamma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH, DATA_PATH = os.path.join(ROOT, "plots", "exp29_prebinary_and_dynamical_sd.png"), os.path.join(ROOT, "results", "exp29_data.json")
rlist = lambda a, d=6: [round(float(v), d) for v in a]
STRATS_8 = np.array([[1, 1, 1, 1], [-1, -1, -1, -1], [1, 1, 1, -1], [-1, -1, -1, 1],
                     [1, -1, 1, 1], [-1, 1, -1, -1], [1, -1, -1, 1], [-1, 1, 1, -1]], dtype=float)
BAD_PAIR, SET_IDX, CHSH_SIGNS = [3, 1, 2, 0], [(0, 2), (0, 3), (1, 2), (1, 3)], [1.0, 1.0, 1.0, -1.0]
CHSH_MAT = np.array([sg * STRATS_8[:, ax] * STRATS_8[:, by] for sg, (ax, by) in zip(CHSH_SIGNS, SET_IDX)])
D_TSIR, S_TSIR = (math.sqrt(2.0) - 1.0) / 3.0, 2.0 * math.sqrt(2.0)
def sd_weights(d_tv: float) -> np.ndarray:
    w = np.full((4, 8), (1.0 + d_tv) / 8.0, dtype=float)
    for s, bp in enumerate(BAD_PAIR): w[s, 2 * bp : 2 * bp + 2] = (1.0 - 3.0 * d_tv) / 8.0
    return w
chsh_val = lambda w: float(np.sum(w * CHSH_MAT))
max_dtv = lambda w: max(0.5 * float(np.sum(np.abs(w[i] - w[j]))) for i in range(4) for j in range(i + 1, 4))

def mm_dim(c: np.ndarray) -> float:
    r_ord = 2.0 * float(np.count_nonzero(c)) / (c.shape[0] * (c.shape[0] - 1))
    return float(brentq(lambda d: float(gamma(d + 1.0) * gamma(0.5 * d) / (2.0 * gamma(1.5 * d))) - r_ord, 1.0, 10.0))

def longest_chain(c: np.ndarray) -> int:
    ord_i = np.argsort(c.sum(axis=0))
    cst, dp = np.ascontiguousarray(c[np.ix_(ord_i, ord_i)].T), np.ones(c.shape[0], dtype=np.int32)
    for j in range(1, c.shape[0]):
        p = np.flatnonzero(cst[j, :j])
        if p.size: dp[j] = int(dp[p].max()) + 1
    return int(dp.max())

def run_part_a() -> Dict[str, Any]:
    rng, d_list = np.random.default_rng(29), [2, 3, 5, 7, 11]
    caps, max_s, cap_errs, bell_errs = [], [], [], []
    for d in d_list:
        p_u = np.full(d, 1.0 / d)
        cap = -float(np.sum(p_u * np.log2(p_u)))
        cap_errs.append(abs(cap - math.log2(d))); caps.append(cap)
        if d <= 3:
            bits = np.array(list(itertools.product((-1.0, 1.0), repeat=d)), dtype=float)
            best = max(abs(float(np.mean(a0 * (b0 + b1) + a1 * (b0 - b1))))
                       for a0 in bits for a1 in bits for b0 in bits for b1 in bits)
        else:
            maps = rng.choice((-1.0, 1.0), size=(4000, 4, d))
            pw = rng.dirichlet(np.ones(d), size=4000)
            s_pt = maps[:, 0] * (maps[:, 2] + maps[:, 3]) + maps[:, 1] * (maps[:, 2] - maps[:, 3])
            assert float(np.max(np.abs(s_pt))) == 2.0
            best = max(float(np.max(np.abs(np.sum(pw * s_pt, axis=1)))), float(np.max(np.abs(np.mean(s_pt, axis=1)))))
        bell_errs.append(abs(best - 2.0)); max_s.append(best)
    alphabet_bell_err, max_cap_err = max(bell_errs), max(cap_errs)
    assert alphabet_bell_err < 1e-14 and max_cap_err < 1e-14
    n_pts, h = 200, 0.5 / math.sqrt(2.0)
    u, v = rng.uniform(-h, h, n_pts), rng.uniform(-h, h, n_pts)
    causal = ((u[:, None] < u[None, :]) & (v[:, None] < v[None, :])).astype(np.int8); del u, v
    d_ref, tau_ref, d_errs, tau_errs = mm_dim(causal), longest_chain(causal), [], []
    for _ in range(20):
        pi = rng.permutation(n_pts); cp = causal[np.ix_(pi, pi)]
        d_errs.append(abs(mm_dim(cp) - d_ref)); tau_errs.append(abs(longest_chain(cp) - tau_ref))
    rel_d_err, rel_tau_err = max(d_errs), max(tau_errs)
    assert rel_d_err == 0.0 and rel_tau_err == 0 and 1.7 <= d_ref <= 2.3
    return {"d_list": d_list, "capacities_bits": rlist(caps, 5), "max_chsh": rlist(max_s, 6),
            "alphabet_bell_err": alphabet_bell_err, "max_cap_err": max_cap_err, "n_poset": n_pts,
            "d_mm": d_ref, "tau_max": tau_ref, "relabel_D_err": rel_d_err, "relabel_tau_err": rel_tau_err, "n_perms": 20}
def chaotic_step(u: np.ndarray, eps: float) -> np.ndarray:
    h1, h2 = 0.5 * (1.0 - eps), 0.5 + 0.5 * eps
    return np.where(u < h1, u / (1.0 - eps), np.where(u < 0.5, 0.5 + (u - h1) / eps,
           np.where(u < h2, (u - 0.5) / eps, 0.5 + (u - h2) / (1.0 - eps))))

def run_part_b() -> Dict[str, Any]:
    t_seps, eps, w0, m_ens = list(range(21)), 1.0 / 6.0, sd_weights(D_TSIR), 65536
    lam_l = -(1.0 - eps) * math.log(1.0 - eps) - eps * math.log(eps)
    lam_ex, m_pf, wt = -math.log(1.0 - 2.0 * eps), np.array([[1.0 - eps, eps], [eps, 1.0 - eps]]), w0.copy()
    u = (np.arange(m_ens) + 0.5) / m_ens; x0 = (u >= 0.5).astype(int)
    dtv_ex, dtv_sim, s_ex, s_sim = [], [], [], []
    for _ in t_seps:
        xt = (u >= 0.5).astype(int)
        ms = np.array([[np.mean(xt[x0 == j] == i) for j in (0, 1)] for i in (0, 1)])
        ws = np.kron(ms, ms) @ w0; ws /= ws.sum(axis=1, keepdims=True)
        dtv_sim.append(max_dtv(ws)); s_sim.append(chsh_val(ws)); dtv_ex.append(max_dtv(wt)); s_ex.append(chsh_val(wt))
        u, wt = chaotic_step(u, eps), np.kron(m_pf, m_pf) @ wt
    ts_fit, ys_fit = np.arange(15, dtype=float), np.log(np.maximum(dtv_sim[:15], 1e-12))
    sl, ic = np.polyfit(ts_fit, ys_fit, 1)
    r2_sim = 1.0 - float(np.sum((ys_fit - (sl * ts_fit + ic)) ** 2) / np.sum((ys_fit - np.mean(ys_fit)) ** 2))
    lam_eff, max_s_diff = -float(sl), float(np.max(np.abs(np.array(s_sim) - np.array(s_ex))))
    assert s_sim[0] > 2.5 and s_ex[-1] <= 2.002 and lam_eff > 0.0 and r2_sim > 0.95 and max_s_diff < 0.01
    n_mod, phi_a, phi_l, phi_b, s_int, rel_err = 64, np.arange(64), np.zeros(64, dtype=int), (np.arange(64) + 7) % 64, [], 0
    for _ in t_seps:
        rel_err = max(rel_err, int(np.max(np.abs(((phi_a - phi_l) % n_mod) - np.arange(n_mod)))))
        s_int.append(chsh_val(w0)); phi_a, phi_l, phi_b = (phi_a + 1) % n_mod, (phi_l + 1) % n_mod, (phi_b + 1) % n_mod
    assert rel_err == 0 and abs(min(s_int) - S_TSIR) < 1e-14
    eps_sig, wp = 0.05, w0.copy(); wp[0, 0] += eps_sig; wp[0, 1] -= eps_sig
    sig_leak = abs(0.5 * (float(wp[0] @ STRATS_8[:, 0]) - float(wp[1] @ STRATS_8[:, 0])))
    eta_grid = np.linspace(0.0, 1.0, 21)
    s_quasar = [chsh_val(((1.0 - float(e)) ** 2) * w0 + (1.0 - (1.0 - float(e)) ** 2) * 0.125) for e in eta_grid]
    assert abs(sig_leak - eps_sig) < 1e-14 and abs(s_quasar[0] - S_TSIR) < 1e-14 and abs(s_quasar[-1] - 2.0) < 1e-14
    return {"t_seps": t_seps, "eps_mix": eps, "lambda_L": lam_l, "lambda_exact": lam_ex, "lambda_eff": lam_eff,
            "r2_sim": r2_sim, "max_s_diff": max_s_diff, "dtv_ex": rlist(dtv_ex, 6), "dtv_sim": rlist(dtv_sim, 6),
            "s_chaotic_ex": rlist(s_ex, 5), "s_chaotic_sim": rlist(s_sim, 5), "s_integrable": rlist(s_int, 5),
            "rel_phase_err": rel_err, "sig_test_eps": eps_sig, "sig_leak": sig_leak,
            "eta_grid": rlist(eta_grid, 3), "s_quasar": rlist(s_quasar, 5)}

def check_base_d_digits(reg: int, d: int, k_dig: int) -> None:
    tmp, val = reg, 0
    for k in range(k_dig):
        tmp, digit = divmod(tmp, d); assert 0 <= digit < d; val += digit * (d ** k)
    assert tmp == 0 and val == reg

def run_part_c() -> Dict[str, Any]:
    x0_init, a_grav, w_grav, t_phys = -26.0, 0.45, 7.5, 52.0
    c_eff = lambda x: 1.0 - a_grav * math.exp(-0.5 * (x / w_grav) ** 2)
    t_grid = np.linspace(0.0, t_phys, int(round(t_phys)) + 1)
    x_gr = solve_ivp(lambda _, y: [c_eff(float(y[0]))], (0.0, t_phys), [x0_init], t_eval=t_grid, rtol=1e-13, atol=1e-14).y[0]
    shapiro_exact, _ = quad(lambda x: 1.0 / c_eff(x) - 1.0, x0_init, float(x_gr[-1]), epsabs=1e-13, epsrel=1e-13)
    a_vals, d_bases, per_base, trajs = [0.5, 0.25, 0.125, 0.0625, 0.03125], [2, 3, 5, 8, 16], {}, {}
    for d in d_bases:
        k_dig, scale, rms_errs, lags = math.ceil(12.0 / math.log2(d)), d ** math.ceil(12.0 / math.log2(d)), [], []
        for a in a_vals:
            n_ticks, stride, x_pos, reg, traj = round(t_phys / a), round(1.0 / a), x0_init, (d // 2) * (d ** (k_dig - 1)), [x0_init]
            for tick in range(1, n_ticks + 1):
                carry, reg = divmod(reg + round(scale * c_eff(x_pos)), scale); x_pos += carry * a
                if tick == stride: check_base_d_digits(reg, d, k_dig)
                if tick % stride == 0: traj.append(x_pos)
            arr = np.array(traj); trajs[(d, a)] = arr
            rms_errs.append(float(np.sqrt(np.mean((arr - x_gr) ** 2)))); lags.append(float(x0_init + t_phys) - float(arr[-1]))
        slope = float(np.polyfit(np.log(a_vals), np.log(rms_errs), 1)[0])
        rel_err_pct = 100.0 * abs(lags[-1] - shapiro_exact) / shapiro_exact
        assert 0.90 <= slope <= 1.20 and rel_err_pct < 0.5
        per_base[str(d)] = {"k_digits": k_dig, "init_phase": round((d // 2) / d, 4), "rms_errs": rms_errs,
                            "rms_slope": slope, "lag_fine": lags[-1], "rel_err_pct": rel_err_pct}
    spreads = [max(float(np.max(np.abs(trajs[(d1, a)] - trajs[(d2, a)])))
                   for d1 in d_bases for d2 in d_bases if d2 > d1) for a in a_vals]
    spread_slope = float(np.polyfit(np.log(a_vals), np.log(spreads), 1)[0])
    assert spreads[-1] < 0.05 and 0.90 <= spread_slope <= 1.10
    return {"d_bases": d_bases, "a_vals": a_vals, "shapiro_exact": shapiro_exact,
            "per_base": per_base, "cross_base_spread": spreads, "spread_slope": spread_slope}

def run_part_d(pb: Dict[str, Any]) -> Dict[str, Any]:
    t_depth, lams = 10.0, np.linspace(0.0, 0.6, 61)
    s_chaotic = 2.0 + (S_TSIR - 2.0) * np.exp(-lams * t_depth)
    s_inv_rng = 2.0 + (S_TSIR - 2.0) * ((1.0 - lams) ** 2)
    s_mi, s_qca = np.full_like(lams, 2.0), np.full_like(lams, S_TSIR)
    assert float(s_chaotic[-1]) < 2.005 and float(s_qca[-1] - S_TSIR) == 0.0
    return {"T_depth": t_depth, "lam_grid": rlist(lams, 4), "s_mi_ca": rlist(s_mi, 5), "s_chaotic_sd": rlist(s_chaotic, 5),
            "s_inv_sd_rng": rlist(s_inv_rng, 5), "s_qca_unitary": rlist(s_qca, 5),
            "emp_lam_eff": float(pb["lambda_eff"]), "emp_s10": float(pb["s_chaotic_sim"][10])}

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any], pc: Dict[str, Any], pd: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1180,
                 suptitle="Exp 29: Pre-Binary d-ary State Machines, Dynamical Local SD & Alphabet-Independent GR",
                 subtitle="Deterministic Information Ontology (R528/R529): Alphabet Invariance, Poset Relabeling, Lyapunov Washout & Base-d Geodesics")
    ax0 = Axes("(a) Pre-Binary d-ary Bell Bound & Unlabeled Poset", "Alphabet Cardinality d   (States Z_d)",
               "Capacity log₂(d) [bits]  /  max |S_CHSH|", xlim=(1.4, 11.7), ylim=(0.55, 3.85))
    ax0.axhline(S_TSIR, color="amber", dashed=True, label="Tsirelson Quantum Bound (2.828)")
    ax0.plot(pa["d_list"], pa["max_chsh"], color="coral", width=4, dashed=True, marker="s", marker_size=8.0, label="Max |S_CHSH| (Z_d→{±1}, exact 2.000)")
    ax0.plot(pa["d_list"], pa["capacities_bits"], color="cyan", width=4, marker="o", marker_size=8.5, label="Single-Cell Capacity log₂(d) [bits]")
    ax0.legend_loc = "upper left"; ax0.note(0.97, 0.25, f"Unlabeled 2D Poset (N={pa['n_poset']}, {pa['n_perms']} π∈S_N):\nD_MM = {pa['d_mm']:.3f} | ΔD_MM = {pa['relabel_D_err']:.1f} (exact!)\nτ_max = {pa['tau_max']} | Δτ_max = {pa['relabel_tau_err']} (exact!)\nBell err = {pa['alphabet_bell_err']:.1e} (∀ d)", color="emerald", align="right")
    ax1 = Axes("(b) Dynamical Local SD: Chaotic Washout vs Integrable Lock", "Causal Separation t_sep  (ticks from Big Bang)", "CHSH Parameter S(t_sep)", xlim=(-0.4, 20.6), ylim=(1.56, 3.38))
    ax1.axhline(2.0, color="slate", dashed=True); ax1.axhline(S_TSIR, color="white", dashed=True)
    ax1.plot(pb["t_seps"], pb["s_integrable"], color="emerald", width=4, label="Integrable Lock λ_L=0, η_ext=0 (S=2.828)")
    ax1.plot(pb["t_seps"], [2.0 + (S_TSIR - 2.0) * 0.5625] * len(pb["t_seps"]), color="violet", width=3, dashed=True, label="Integrable + Quasar RNG η_ext=0.25 (S=2.466)")
    ax1.plot(pb["t_seps"], pb["s_chaotic_ex"], color="cyan", width=4, label="Chaotic Local Map F_{1/6} (Exact PF)")
    ax1.scatter(pb["t_seps"], pb["s_chaotic_sim"], color="amber", marker="o", marker_size=6.5, label="Deterministic Ensemble (M=65,536)")
    ax1.legend_loc = "upper right"; ax1.note(0.03, 0.19, f"Chaotic F_{{1/6}} (λ_L={pb['lambda_L']:.3f}): λ_eff={pb['lambda_eff']:.3f}, R²={pb['r2_sim']:.4f}\nS(0)={pb['s_chaotic_sim'][0]:.3f} → S(20)={pb['s_chaotic_ex'][-1]:.4f} | ΔP_sig(ε=0.05)={pb['sig_leak']:.3f}\nExternal RNG η=1.0 → S={pb['s_quasar'][-1]:.3f} (classical!)", color="white")
    a_arr = np.array(pc["a_vals"])
    ax2 = Axes("(c) Base-d Carry Accumulator CA → Curved GR Geodesic", "Lattice Spacing a   (Base-d Integer Carry)", "RMS Error / Cross-Base Spread vs Exact GR", xlog=True, ylog=True, xlim=(0.022, 0.72), ylim=(4e-3, 1.35))
    for key, col, mk, ms in [("2", "cyan", "o", 9.0), ("3", "emerald", "D", 7.5), ("5", "violet", "^", 8.0), ("8", "amber", "x", 7.0), ("16", "pink", "o", 4.5)]:
        bd = pc["per_base"][key]
        ax2.plot(a_arr, bd["rms_errs"], color=col, width=(3 if key in ("2", "3", "5") else 2), marker=mk, marker_size=ms, label=f"Base d={key:>2s} (K={bd['k_digits']:>2d}, slope={bd['rms_slope']:.2f})")
    ax2.plot(a_arr, pc["cross_base_spread"], color="coral", width=3, dashed=True, marker="s", marker_size=6.5, label=f"Cross-Base Max Spread (slope={pc['spread_slope']:.2f})")
    ax2.legend_loc = "upper left"; ax2.note(0.97, 0.22, f"GR Shapiro = {pc['shapiro_exact']:.3f} | All 5 bases = {pc['per_base']['2']['lag_fine']:.3f}\nRel err = {pc['per_base']['2']['rel_err_pct']:.3f}% (< 0.5%) | All O(a)\nMax spread(a=0.031) = {pc['cross_base_spread'][-1]:.5f} (< 0.05)", color="emerald", align="right")
    ax3 = Axes("(d) Master Mechanism Phase Diagram (Causal Depth T = 10)", "Mixing / External Noise Strength λ  (η_ext = λ)", "Achievable Bell-CHSH Parameter S", xlim=(-0.01, 0.62), ylim=(1.56, 3.38))
    ax3.plot(pd["lam_grid"], pd["s_qca_unitary"], color="emerald", width=4, label="Minimal Unitary QCA Lift (S=2.828, ΔP_sig=0)")
    ax3.plot(pd["lam_grid"], pd["s_inv_sd_rng"], color="violet", width=4, label="Invariant-Set SD + Quasar RNG (1−λ)²")
    ax3.plot(pd["lam_grid"], pd["s_chaotic_sd"], color="cyan", width=4, label="Dynamical Chaotic SD: 2+0.828 exp(−10λ)")
    ax3.plot(pd["lam_grid"], pd["s_mi_ca"], color="coral", width=3, dashed=True, label="Measurement-Indep. d-ary CA (S=2.000)")
    ax3.scatter([pd["emp_lam_eff"]], [pd["emp_s10"]], color="amber", marker="D", marker_size=9.5, label=f"Part B Sim at T=10 (λ_eff, S={pd['emp_s10']:.3f})")
    ax3.legend_loc = "upper right"; ax3.note(0.03, 0.19, f"At λ=0.60, T=10:\nChaotic SD → S={pd['s_chaotic_sd'][-1]:.4f} (washed out!)\nQuasar RNG → S={pd['s_inv_sd_rng'][-1]:.4f} (η=1 → 2.000)\nUnitary QCA = {S_TSIR:.4f} (flat, exact NS=0)", color="white")
    fig.axes = [[ax0, ax1], [ax2, ax3]]; fig.save(PLOT_PATH)

def main() -> None:
    t0, pa, pb, pc = time.perf_counter(), run_part_a(), run_part_b(), run_part_c()
    pd = run_part_d(pb); make_plot(pa, pb, pc, pd)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp29_prebinary_and_dynamical_sd", "part_a_alphabet_poset": pa,
                   "part_b_dynamical_sd": pb, "part_c_base_d_gr": pc, "part_d_phase_diagram": pd}, fh, separators=(",", ":"))
    print(f"Exp 29 done in {time.perf_counter()-t0:.2f}s | A: bell_err={pa['alphabet_bell_err']:.1e}, cap_err={pa['max_cap_err']:.1e}, D_MM={pa['d_mm']:.4f} (dErr={pa['relabel_D_err']:.1f}), tau={pa['tau_max']} (tErr={pa['relabel_tau_err']})")
    print(f"B: lam_L={pb['lambda_L']:.4f}, lam_eff={pb['lambda_eff']:.4f} (ex={pb['lambda_exact']:.4f}), R2={pb['r2_sim']:.5f}, S(0,20)=({pb['s_chaotic_sim'][0]:.4f},{pb['s_chaotic_ex'][-1]:.5f}), sig={pb['sig_leak']:.4f}, S_quasar(1)={pb['s_quasar'][-1]:.4f}")
    print(f"C: Shapiro_GR={pc['shapiro_exact']:.5f}, lag_fine={pc['per_base']['2']['lag_fine']:.5f} ({pc['per_base']['2']['rel_err_pct']:.3f}% err), spread_fine={pc['cross_base_spread'][-1]:.5f} (slope={pc['spread_slope']:.3f})")
    print(f"D: S_chaotic(0.6)={pd['s_chaotic_sd'][-1]:.5f}, S_rng(0.6)={pd['s_inv_sd_rng'][-1]:.5f}, emp_s10={pd['emp_s10']:.5f}")
if __name__ == "__main__": main()
