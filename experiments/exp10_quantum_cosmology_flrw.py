"""Exp 10: Quantum Cosmology — WDW-to-FLRW Convergence, Planck Bounce & Adiabatic Particle Creation."""
from __future__ import annotations
import json, math, os, sys, time
from typing import Any, Callable, Dict, List, Tuple
import numpy as np
from scipy.integrate import solve_ivp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH, DATA_PATH = os.path.join(ROOT, "plots", "exp10_quantum_cosmology_flrw.png"), os.path.join(ROOT, "results", "exp10_data.json")
rlist = lambda a, d=8: [round(float(v), d) for v in a]
flrw_a = lambda phis, a_max, phi_t: a_max / np.sqrt(np.cosh(2.0 * (phis - phi_t)))
mode_freqs = lambda k, m, ap, bp: (np.sqrt(k ** 2 + m ** 2 * (ap - bp)), np.sqrt(k ** 2 + m ** 2 * (ap + bp)))

def solve_wdw(x_min: float, x_max: float, ng: int, hbar: float, v_fn: Callable[[np.ndarray], np.ndarray], x0: float, px0: float, sig: float, phis: np.ndarray) -> Dict[str, Any]:
    dx, idx = (x_max - x_min) / (ng + 1), np.arange(1, ng + 1, dtype=np.float64)
    x, s = x_min + idx * dx, math.sqrt(2.0 / (ng + 1)) * np.sin(math.pi * np.outer(idx, idx) / (ng + 1))
    evals, evecs = np.linalg.eigh((s * ((hbar * math.pi * idx / (x_max - x_min)) ** 2)[None, :]) @ s.T + np.diag(v_fn(x)))
    if float(evals[0]) <= 0.0:
        raise ValueError(f"Non-positive Theta eigenvalue: {evals[0]}")
    psi0 = np.exp(-0.5 * ((x - x0) / sig) ** 2 + 1j * px0 * (x - x0) / hbar)
    psi0 /= math.sqrt(float(np.sum(np.abs(psi0) ** 2) * dx))
    c, w = (evecs.T @ psi0) * math.sqrt(dx), np.sqrt(evals)
    prob = np.abs((evecs @ (c[:, None] * np.exp(-1j * np.outer(w, phis) / hbar))) / math.sqrt(dx)) ** 2 * dx
    xm = x @ prob
    return {"a_mean": np.exp(x) @ prob, "x_mean": xm, "a_ehren": np.exp(xm), "p_phi_exp": float(np.sum(np.abs(c) ** 2 * w)), "max_unitarity_err": float(np.max(np.abs(np.sum(prob, axis=0) - 1.0)))}

def run_part_a() -> Dict[str, Any]:
    p_phi, x0, s_sc = 2.0, -0.50, 0.45
    a_max, a0, px0 = math.sqrt(p_phi), math.exp(x0), math.sqrt(p_phi ** 2 - math.exp(4.0 * x0))
    phi_t = 0.5 * math.acosh((a_max / a0) ** 2)
    phis_c = np.linspace(0.0, 2.0 * phi_t, 241)
    a_gr_c = flrw_a(phis_c, a_max, phi_t)
    x_gr_c, conv, trajs = np.log(a_gr_c), [], {}
    for hb, ng in [(0.20, 180), (0.10, 240), (0.05, 320), (0.025, 420), (0.0125, 540)]:
        res = solve_wdw(-2.4, 1.15, ng, hb, lambda xv: np.exp(4.0 * xv), x0, px0, s_sc * math.sqrt(hb), phis_c)
        conv.append({"hbar_eff": hb, "sigma_x": s_sc * math.sqrt(hb), "p_phi_expect": res["p_phi_exp"], "sup_err_a": float(np.max(np.abs(res["a_mean"] - a_gr_c))), "sup_err_x": float(np.max(np.abs(res["x_mean"] - x_gr_c))), "sup_err_exp_x": float(np.max(np.abs(res["a_ehren"] - a_gr_c))), "max_unitarity_err": res["max_unitarity_err"]})
        if hb in (0.20, 0.05, 0.0125):
            trajs[str(hb)] = rlist(res["a_mean"], 6)
    lhb, lea = np.log([r["hbar_eff"] for r in conv]), np.log([r["sup_err_a"] for r in conv])
    sl_a, int_a = np.polyfit(lhb, lea, 1)
    sl_x, r2_a = float(np.polyfit(lhb, np.log([r["sup_err_x"] for r in conv]), 1)[0]), float(1.0 - np.sum((lea - (int_a + sl_a * lhb)) ** 2) / np.sum((lea - np.mean(lea)) ** 2))
    a_p, hb_b, phis_b = 0.25, 0.025, np.linspace(0.0, 5.2, 421)
    kp, rho_c, a_gr_b = (p_phi ** 2) * (a_p ** 6), (p_phi ** 2) / (a_p ** 6), flrw_a(phis_b, a_max, phi_t)
    px0_b = math.sqrt(p_phi ** 2 - math.exp(4.0 * x0) - kp * math.exp(-6.0 * x0))
    rb = solve_wdw(-1.95, 1.15, 440, hb_b, lambda xv: np.exp(4.0 * xv) + kp * np.exp(-6.0 * xv), x0, px0_b, s_sc * math.sqrt(hb_b), phis_b)
    a_lqc_q = rb["a_mean"]
    sol = solve_ivp(lambda _, y: [y[1] / p_phi, (-2.0 * math.exp(4.0 * y[0]) + 3.0 * kp * math.exp(-6.0 * y[0])) / p_phi], (0.0, 5.2), [x0, px0_b], t_eval=phis_b, rtol=1e-11, atol=1e-13)
    a_lqc_cl, post = np.exp(sol.y[0]), phis_b > phi_t + 0.5
    ib = int(np.where(post)[0][np.argmin(a_lqc_q[post])])
    phi_b, a_min_q = float(phis_b[ib]), float(a_lqc_q[ib])
    rho_max_q, phi_t2 = (p_phi ** 2) / (a_min_q ** 6), 2.0 * phi_b - phi_t
    a_gr_post, pmask = flrw_a(phis_b, a_max, phi_t2), (phis_b >= phi_b + 0.7) & (phis_b <= phi_t2 + 0.5)
    return {"p_phi_classical": p_phi, "a_max": a_max, "a0": a0, "phi_turn": phi_t, "phis_conv": rlist(phis_c, 5), "a_gr_conv": rlist(a_gr_c, 6), "wdw_trajectories": trajs, "convergence": conv, "slope_a": float(sl_a), "r2_a": r2_a, "slope_x": sl_x, "max_unitarity_err_all": float(max(r["max_unitarity_err"] for r in conv)), "bounce": {"hbar_eff": hb_b, "a_planck": a_p, "kappa_p": kp, "rho_c": rho_c, "phi_bounce": phi_b, "phi_turn_post": phi_t2, "a_min_quantum": a_min_q, "a_min_classical_lqc": float(np.min(a_lqc_cl[post])), "rho_max_quantum": rho_max_q, "rho_max_over_rho_c": rho_max_q / rho_c, "a_gr_at_phi_end": float(a_gr_b[-1]), "rho_gr_at_phi_end": (p_phi ** 2) / (float(a_gr_b[-1]) ** 6), "post_bounce_gr_rejoin_max_err": float(np.max(np.abs(a_lqc_q[pmask] - a_gr_post[pmask]))), "max_unitarity_err": rb["max_unitarity_err"], "phis": rlist(phis_b, 5), "a_gr": rlist(a_gr_b, 6), "a_gr_post": rlist(a_gr_post, 6), "a_lqc_quantum": rlist(a_lqc_q, 6), "a_lqc_classical": rlist(a_lqc_cl, 6)}}

def bd_beta2(k: np.ndarray, t_exp: float, m: float, ap: float, bp: float) -> np.ndarray:
    wi, wo = mode_freqs(k, m, ap, bp)
    return (np.sinh(0.5 * math.pi * t_exp * (wo - wi)) ** 2) / (np.sinh(math.pi * t_exp * wi) * np.sinh(math.pi * t_exp * wo))

def bogoliubov_yoshida6(k_vals: np.ndarray, t_exp: float, m: float, ap: float, bp: float) -> Tuple[np.ndarray, float, float]:
    act = bd_beta2(k_vals, t_exp, m, ap, bp) > 1e-16
    ka = k_vals[act]
    wi, wo = mode_freqs(ka, m, ap, bp)
    emax = 17.0 * t_exp
    n_steps = max(300, int(math.ceil(2.0 * emax / min(0.032 / max(float(np.max(wo)), 1.0), 0.08 * t_exp))))
    h, w1, w2, w3 = 2.0 * emax / n_steps, -1.1776799841788700, 0.2355732133593570, 0.7845136104775600
    w0 = 1.0 - 2.0 * (w1 + w2 + w3)
    ds = [d * h for d in (w3, w2, w1, w0, w1, w2, w3)]
    cs = [c * h for c in (0.5 * w3, 0.5 * (w3 + w2), 0.5 * (w2 + w1), 0.5 * (w1 + w0), 0.5 * (w0 + w1), 0.5 * (w1 + w2), 0.5 * (w2 + w3), 0.5 * w3)]
    q, k2a, m2b, inv_t, eta = (1.0 / np.sqrt(2.0 * wi)).astype(np.complex128), ka ** 2 + m ** 2 * ap, m ** 2 * bp, 1.0 / t_exp, -emax
    p = (-1j * wi * q).astype(np.complex128)
    for _ in range(n_steps):
        for j in range(7):
            q += cs[j] * p; eta += cs[j]; p -= ds[j] * (k2a + m2b * math.tanh(eta * inv_t)) * q
        q += cs[7] * p; eta += cs[7]
    wr, al, be = np.real(1j * (np.conj(q) * p - np.conj(p) * q)), (wo * q + 1j * p) / np.sqrt(2.0 * wo), (wo * q - 1j * p) / np.sqrt(2.0 * wo)
    na, nk = np.abs(be) ** 2, np.zeros_like(k_vals)
    nk[act] = na
    return nk, float(np.max(np.abs(wr - 1.0))), float(np.max(np.abs(np.abs(al) ** 2 - na - 1.0)))

def run_part_b() -> Dict[str, Any]:
    m, a_in, a_out = 1.0, 0.22, 3.0
    ap, bp, ug = 0.5 * (a_out ** 2 + a_in ** 2), 0.5 * (a_out ** 2 - a_in ** 2), np.linspace(-0.999, 0.999, 20001)
    c_h = float(np.max(bp * (1.0 - ug ** 2) / (2.0 * (ap + bp * ug) ** 1.5)))
    gamma_ex, kq, sidx = 2.0 * math.pi * a_in * c_h, np.linspace(0.0, 3.6, 145), np.arange(0, 89, 2)
    dk, woq = float(kq[1] - kq[0]), np.sqrt(kq ** 2 + (m * a_out) ** 2)
    rho_int = lambda nk: float(np.trapz((kq ** 2) * woq * nk, dx=dk) / (2.0 * math.pi ** 2 * a_out ** 4))
    sweep, spectra = [], {}
    for te in [0.5, 0.75, 1.0, 1.5, 2.2, 3.2, 4.5, 6.0, 8.0, 10.0]:
        hm = c_h / te
        nn, we, be = bogoliubov_yoshida6(kq, te, m, ap, bp)
        ne = bd_beta2(kq, te, m, ap, bp)
        sig, n0 = ne > 1e-10, float(nn[0])
        sweep.append({"T_exp": te, "H_max": hm, "m_over_H": m / hm, "n0_num": n0, "n0_exact": float(ne[0]), "squeezing_r0": float(math.asinh(math.sqrt(max(n0, 0.0)))), "rho_created_num": rho_int(nn), "rho_created_exact": rho_int(ne), "max_rel_err_bd": float(np.max(np.abs(nn[sig] - ne[sig]) / ne[sig])), "max_wronskian_err": we, "max_bogoliubov_err": be})
        if te in {0.5, 1.5, 3.2, 6.0}:
            spectra[str(te)] = {"T_exp": te, "m_over_H": m / hm, "n_num": rlist(nn[sidx], 12), "n_exact": rlist(ne[sidx], 12)}
    rats = np.array([r["m_over_H"] for r in sweep])
    asy = rats >= 1.5
    s_n0, i_n0 = np.polyfit(rats[asy], np.log([r["n0_num"] for r in sweep])[asy], 1)
    s_rho, i_rho = np.polyfit(rats[asy], np.log([r["rho_created_num"] for r in sweep])[asy], 1)
    return {"m": m, "a_in": a_in, "a_out": a_out, "A": ap, "B": bp, "c_H": c_h, "gamma_exact": gamma_ex, "k_spec": rlist(kq[sidx], 5), "spectra": spectra, "sweep": sweep, "asy_slope_ln_n0": float(s_n0), "asy_intercept_ln_n0": float(i_n0), "asy_slope_ln_rho": float(s_rho), "asy_intercept_ln_rho": float(i_rho), "max_rel_err_bd_all": float(max(r["max_rel_err_bd"] for r in sweep)), "max_wronskian_err_all": float(max(r["max_wronskian_err"] for r in sweep)), "max_bogoliubov_err_all": float(max(r["max_bogoliubov_err"] for r in sweep))}

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1160, suptitle="Exp 10: Quantum Cosmology — WDW→FLRW Convergence, Planck Bounce & Adiabatic GR Limit", subtitle="Minisuperspace Relational Wheeler-DeWitt Dynamics & Exact Birrell-Davies Cosmological Particle Creation")
    b, phis_c, phis_b = pa["bounce"], np.array(pa["phis_conv"]), np.array(pa["bounce"]["phis"])
    ax0 = Axes("(a) WDW Quantum FLRW → Classical GR & Planck Bounce", "Relational Scalar Clock φ", "Scale Factor ⟨â(φ)⟩", xlim=(0.0, 5.2), ylim=(0.0, 1.64))
    ax0.axhline(b["a_planck"], color="gold", dashed=True, label=f"Planck Scale a_P = {b['a_planck']:.2f}")
    for x, y, c, w, d, lb in [(phis_b, b["a_gr_post"], "slate", 2, True, None), (phis_b, b["a_gr"], "white", 4, True, "Exact GR: a_max sech½(2Δφ)"), (phis_c, pa["wdw_trajectories"]["0.2"], "coral", 3, False, "WDW ℏ_eff = 0.20"), (phis_c, pa["wdw_trajectories"]["0.0125"], "cyan", 4, False, "WDW ℏ_eff = 0.0125"), (phis_b, b["a_lqc_quantum"], "emerald", 4, False, "LQC Bounce (ℏ_eff = 0.025)")]:
        ax0.plot(x, y, color=c, width=w, dashed=d, label=lb)
    ax0.note(0.03, 0.96, f"Bounce: a_min={b['a_min_quantum']:.3f}, ρ_max/ρ_c={b['rho_max_over_rho_c']:.3f}\nGR at φ=5.2: a={b['a_gr_at_phi_end']:.3f} → singularity", color="emerald", align="left")
    hbs, eas, exs = (np.array([r[k] for r in pa["convergence"]]) for k in ("hbar_eff", "sup_err_a", "sup_err_x"))
    hb_l = np.geomspace(hbs[-1] * 0.82, hbs[0] * 1.18, 60)
    ax1 = Axes("(b) Macroscopic GR Convergence vs ℏ_eff", "Effective Planck Parameter ℏ_eff", "Max Trajectory Error sup_φ |Δ|", xlog=True, ylog=True, xlim=(0.009, 0.28), ylim=(2.0e-3, 0.22))
    ax1.legend_loc = "upper left"
    ax1.plot(hb_l, np.exp(np.polyval([pa["slope_a"], math.log(eas[2]) - pa["slope_a"] * math.log(hbs[2])], np.log(hb_l))), color="amber", dashed=True, width=3, label=f"Power-law fit (slope {pa['slope_a']:.2f})")
    ax1.plot(hbs, eas, color="cyan", marker="o", marker_size=7.5, width=4, label="Scale Factor sup_φ |⟨â⟩ − a_GR|")
    ax1.plot(hbs, exs, color="emerald", marker="s", marker_size=7.0, width=4, label="Canonical sup_φ |⟨x̂⟩ − x_GR| (Ehrenfest)")
    ax1.note(0.96, 0.19, f"WDW slope = {pa['slope_a']:.3f} (R² = {pa['r2_a']:.5f})\nEhrenfest ln(a) slope = {pa['slope_x']:.3f}\nUnitarity |‖Ψ‖²−1| ≤ {pa['max_unitarity_err_all']:.1e}", color="white", align="right")
    ks, kf = np.array(pb["k_spec"]), np.linspace(0.0, 2.2, 200)
    ax2 = Axes("(c) FLRW Bogoliubov Particle Spectrum n_k = |β_k|²", "Comoving Wavenumber k", "Created Mode Occupation n_k = |β_k|²", ylog=True, xlim=(-0.06, 2.28), ylim=(2e-11, 3.8))
    for tk, col, mk in [("0.5", "coral", "o"), ("1.5", "amber", "s"), ("3.2", "cyan", "^"), ("6.0", "violet", "D")]:
        sd = pb["spectra"][tk]
        ax2.plot(kf, bd_beta2(kf, sd["T_exp"], pb["m"], pb["A"], pb["B"]), color=col, width=3)
        ax2.scatter(ks[::2], np.array(sd["n_num"])[::2], color=col, marker=mk, marker_size=6.2, label=f"T={tk}, m/H={sd['m_over_H']:.2f}")
    ax2.note(0.97, 0.11, f"Lines: exact Birrell-Davies | Pts: 6th-symp ODE\nMax rel err: {pb['max_rel_err_bd_all']:.1e} | |W−1| ≤ {pb['max_wronskian_err_all']:.1e}", color="white", align="right")
    sw = pb["sweep"]
    rats, n0s, rhos = (np.array([r[k] for r in sw]) for k in ("m_over_H", "n0_num", "rho_created_num"))
    rl = np.linspace(1.2, float(rats[-1]) * 1.03, 80)
    ax3 = Axes("(d) Macroscopic Adiabatic Limit → Classical GR", "Scale Ratio L_H / λ_C = m / H_max", "Created Energy ρ_cr & IR Mode n_0", ylog=True, xlim=(0.15, float(rats[-1]) * 1.06), ylim=(1e-13, 5.0))
    ax3.plot(rl, np.exp(-pb["gamma_exact"] * rl) * (n0s[-1] / math.exp(-pb["gamma_exact"] * rats[-1])), color="amber", dashed=True, width=3, label=f"Exact exp(−{pb['gamma_exact']:.2f} m/H)")
    ax3.plot(rats, n0s, color="coral", marker="s", marker_size=6.5, width=4, label="IR Occupation n_0 = |β_0|²")
    ax3.plot(rl, np.exp(pb["asy_intercept_ln_rho"] + pb["asy_slope_ln_rho"] * rl), color="slate", dashed=True, width=2)
    ax3.plot(rats, rhos, color="cyan", marker="o", marker_size=6.5, width=4, label="Created Energy ρ_created")
    ax3.note(0.03, 0.20, f"Micro (m/H={rats[0]:.2f}): squeezing r_0={sw[0]['squeezing_r0']:.2f}\nMacro fit d(ln n_0)/d(m/H) = {pb['asy_slope_ln_n0']:.3f} (th −{pb['gamma_exact']:.3f})\nρ_cr drops {rhos[0]/rhos[-1]:.1e}× → classical GR", color="emerald", align="left")
    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_part_a(), run_part_b()
    make_plot(pa, pb)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp10_quantum_cosmology_flrw", "part_a": pa, "part_b": pb}, fh, separators=(",", ":"))
    b = pa["bounce"]
    print(f"Exp 10 done in {time.perf_counter()-t0:.2f}s | A1 slope_a={pa['slope_a']:.4f} (R2={pa['r2_a']:.6f}) slope_x={pa['slope_x']:.4f} | unitarity<={pa['max_unitarity_err_all']:.2e}")
    print(f"A2 Bounce: a_min={b['a_min_quantum']:.4f} (a_P={b['a_planck']}), rho_max/rho_c={b['rho_max_over_rho_c']:.4f}, rejoin={b['post_bounce_gr_rejoin_max_err']:.4e}, unitarity={b['max_unitarity_err']:.2e}")
    print(f"Part B: max_rel_err_BD={pb['max_rel_err_bd_all']:.2e}, max_W_err={pb['max_wronskian_err_all']:.2e}, slope_n0={pb['asy_slope_ln_n0']:.4f}/-{pb['gamma_exact']:.4f}, rho_ratio={pb['sweep'][0]['rho_created_num']/pb['sweep'][-1]['rho_created_num']:.2e}")

if __name__ == "__main__":
    main()
