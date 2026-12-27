"""Exp 25: 't Hooft Permutation CA vs QCA Bell-CHSH, 1+1D Dirac QCA & Curved Clock-Throttled GR Geodesics."""
from __future__ import annotations
import itertools, json, math, os, sys, time
from typing import Any, Dict, List
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.linalg import expm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(ROOT, "plots", "exp25_qca_dirac_and_thooft_ca.png")
DATA_PATH = os.path.join(ROOT, "results", "exp25_data.json")
A_VALS = [0.5, 0.25, 0.125, 0.0625]
rlist = lambda a, d=6: [round(float(v), d) for v in a]
spinor_prob = lambda p_l, p_r: np.abs(p_l) ** 2 + np.abs(p_r) ** 2
log_slope = lambda xs, ys: float(np.polyfit(np.log(xs), np.log(ys), 1)[0])

def run_part_a() -> Dict[str, Any]:
    """'t Hooft 16-state reversible CA unitary embedding vs Bell-CHSH LHV, QCA & superdeterminism."""
    marg, p_mat = (0, 2, 3, 1), np.zeros((16, 16), dtype=float)
    for s in range(16):
        s1 = (marg[(s >> 2) & 3] << 2) | marg[s & 3]
        p_mat[((s1 << 1) & 15) | (s1 >> 3), s] = 1.0
    ortho_err = float(np.linalg.norm(p_mat.T @ p_mat - np.eye(16)))
    eigs, vecs = np.linalg.eig(p_mat)
    h_mat = vecs @ np.diag(-np.angle(eigs)) @ np.linalg.inv(vecs)
    herm_err, embed_err = float(np.linalg.norm(h_mat - h_mat.conj().T)), float(np.linalg.norm(expm(-1j * h_mat) - p_mat))
    assert ortho_err == 0.0 and herm_err < 1e-13 and embed_err < 1e-13

    # Exhaustive 2^4 = 16 deterministic LHV ceiling vs 2-qubit QCA (H x I then CNOT on |00> -> |Phi+>)
    s_lhv_max = float(max(abs(a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1)
                          for a0, a1, b0, b1 in itertools.product((-1.0, 1.0), repeat=4)))
    had = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / math.sqrt(2.0)
    cnot = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)
    psi_bell = cnot @ (np.kron(had, np.eye(2)) @ np.array([1.0, 0.0, 0.0, 0.0], dtype=complex))
    sz, sx = np.array([[1, 0], [0, -1]], dtype=complex), np.array([[0, 1], [1, 0]], dtype=complex)
    corr = lambda ta, tb: float(np.real(psi_bell.conj() @ np.kron(math.cos(ta) * sz + math.sin(ta) * sx,
                                                                  math.cos(tb) * sz + math.sin(tb) * sx) @ psi_bell))
    s_qca = abs(corr(0.0, 0.25 * math.pi) + corr(0.0, -0.25 * math.pi)
                + corr(0.5 * math.pi, 0.25 * math.pi) - corr(0.5 * math.pi, -0.25 * math.pi))
    s_tsirelson = 2.0 * math.sqrt(2.0)
    assert abs(s_lhv_max - 2.0) < 1e-15 and abs(s_qca - s_tsirelson) < 1e-14

    # Superdeterministic CA ensemble mixing lam0=(+1,+1,+1,+1) & lam1=(+1,-1,+1,+1) with bias delta_SD in [0, 0.5]
    deltas = np.linspace(0.0, 0.5, 51)
    s_sd = np.array([abs(((0.5 + d) + (0.5 - d)) + ((0.5 + d) + (0.5 - d))
                         + ((0.5 + d) - (0.5 - d)) - ((0.5 - d) - (0.5 + d))) for d in deltas])
    sd_err = float(np.max(np.abs(s_sd - (2.0 + 4.0 * deltas))))
    assert sd_err < 1e-14
    return {
        "n_states": 16, "ortho_err": ortho_err, "herm_err": herm_err, "embed_err": embed_err,
        "s_lhv_max": s_lhv_max, "s_qca": s_qca, "s_tsirelson": s_tsirelson,
        "qca_tsirelson_err": abs(s_qca - s_tsirelson), "delta_tsirelson": 0.5 * (math.sqrt(2.0) - 1.0),
        "sd_formula_err": sd_err, "deltas": rlist(deltas, 4), "s_sd": rlist(s_sd, 5),
    }

def dirac_qca_step(p_l: np.ndarray, p_r: np.ndarray, theta: float) -> tuple[np.ndarray, np.ndarray]:
    """Strang-symmetrized unitary 1+1D Dirac QCA tick U = C(theta/2) S C(theta/2)."""
    ch, sh = math.cos(0.5 * theta), math.sin(0.5 * theta)
    n_l, n_r = np.roll(ch * p_l - 1j * sh * p_r, -1), np.roll(-1j * sh * p_l + ch * p_r, 1)
    return ch * n_l - 1j * sh * n_r, -1j * sh * n_l + ch * n_r

def run_part_b() -> Dict[str, Any]:
    """1+1D Split-Step Dirac QCA: strict Lieb-Robinson light-cone & O(a^2) continuum Dirac convergence."""
    nx_lc, t_lc = 128, 40
    x0_idx = nx_lc // 2
    p_l, p_r = np.zeros(nx_lc, dtype=complex), np.zeros(nx_lc, dtype=complex)
    p_l[x0_idx], p_r[x0_idx] = 1.0 / math.sqrt(2.0), 1j / math.sqrt(2.0)
    for _ in range(t_lc): p_l, p_r = dirac_qca_step(p_l, p_r, 0.3)
    prob_lc = spinor_prob(p_l, p_r)
    p_outside, uerr_lc = float(np.sum(prob_lc[np.abs(np.arange(nx_lc) - x0_idx) > t_lc])), abs(float(np.sum(prob_lc)) - 1.0)
    assert p_outside < 1e-30 and uerr_lc < 1e-13

    l_phys, mass, sigma, k0, t_phys = 32.0, 0.6, 2.2, 0.8, 4.0
    l2_errs, dens_errs, uerrs = [], [], []
    for a in A_VALS:
        nx = round(l_phys / a)
        xs = np.arange(nx) * a - 0.5 * l_phys
        env = np.exp(-0.5 * (xs / sigma) ** 2) * np.exp(1j * k0 * xs)
        psi0 = np.vstack([env, 0.6j * env])
        psi0 /= np.linalg.norm(psi0)
        # Exact spectral continuum Dirac solution for H_Dirac(k) = -k sigma_z + m sigma_x
        ks = 2.0 * math.pi * np.fft.fftfreq(nx, d=a)
        om, ph = np.sqrt(ks * ks + mass * mass), np.fft.fft(psi0, axis=1)
        ct, fac = np.cos(om * t_phys), np.where(om > 1e-15, np.sin(om * t_phys) / om, t_phys)
        psi_dirac = np.vstack([np.fft.ifft((ct + 1j * fac * ks) * ph[0] - 1j * fac * mass * ph[1]),
                               np.fft.ifft(-1j * fac * mass * ph[0] + (ct - 1j * fac * ks) * ph[1])])
        q_l, q_r = psi0[0].copy(), psi0[1].copy()
        for _ in range(round(t_phys / a)): q_l, q_r = dirac_qca_step(q_l, q_r, mass * a)
        psi_qca = np.vstack([q_l, q_r])
        uerr = abs(float(np.sum(spinor_prob(q_l, q_r))) - 1.0)
        assert uerr < 1e-13
        l2_errs.append(float(np.linalg.norm(psi_qca - psi_dirac)))
        dens_errs.append(float(np.sum(np.abs(spinor_prob(q_l, q_r) - spinor_prob(psi_dirac[0], psi_dirac[1])))))
        uerrs.append(uerr)
    slope = log_slope(A_VALS, l2_errs)
    assert 1.95 <= slope <= 2.15
    return {
        "t_lc": t_lc, "p_outside": p_outside, "uerr_lc": uerr_lc, "a_vals": A_VALS,
        "l2_errs": l2_errs, "dens_errs": dens_errs, "max_uerr": max(uerrs), "conv_slope": slope,
    }

def run_part_c() -> Dict[str, Any]:
    """Curved clock-throttled QCA U2 = S C(-th(x)) S C(th(x)) -> GR geodesic & Shapiro time delay."""
    l_phys, x0_init, x_m, a_grav, w_grav, t_phys, sig, k0 = 112.0, -26.0, 0.0, 0.45, 7.5, 52.0, 1.8, 0.6
    c_eff = lambda x: 1.0 - a_grav * np.exp(-0.5 * ((x - x_m) / w_grav) ** 2)
    t_grid = np.linspace(0.0, t_phys, int(round(t_phys)) + 1)
    x_gr = solve_ivp(lambda t, y: [float(c_eff(y[0]))], (0.0, t_phys), [x0_init], t_eval=t_grid, rtol=1e-13, atol=1e-14).y[0]
    x_flat = x0_init + t_grid
    shapiro_exact, _ = quad(lambda x: 1.0 / float(c_eff(x)) - 1.0, x0_init, float(x_gr[-1]), epsabs=1e-13, epsrel=1e-13)
    assert abs((float(x_flat[-1]) - float(x_gr[-1])) - shapiro_exact) < 1e-10

    rms_errs, shapiro_errs, shapiro_qcas, uerrs = [], [], [], []
    heatmap_arr: np.ndarray | None = None
    qca_traj_fine: List[float] = []
    for a in A_VALS:
        xs = np.arange(round(l_phys / a)) * a - 0.5 * l_phys
        th = np.arccos(c_eff(xs))
        c_th, s_th = np.cos(th), np.sin(th)
        env = np.exp(-0.5 * ((xs - x0_init) / sig) ** 2) * np.exp(1j * k0 * xs)
        # Positive-velocity local eigenstate |u_+(x)> = [sin(theta/2), cos(theta/2)]^T
        p_l, p_r = np.sin(0.5 * th) * env, np.cos(0.5 * th) * env
        norm0 = math.sqrt(float(np.sum(spinor_prob(p_l, p_r))))
        p_l, p_r = p_l / norm0, p_r / norm0
        n_steps, stride, win = round(t_phys / (2.0 * a)), round(1.0 / (2.0 * a)), (xs >= -32.0) & (xs <= 32.0)
        prob0 = spinor_prob(p_l, p_r)
        snaps, x_means = ([prob0[win][::4]] if a == A_VALS[-1] else []), [float(np.sum(xs * prob0))]
        for step in range(1, n_steps + 1):
            n_l, n_r = np.roll(c_th * p_l - s_th * p_r, -1), np.roll(s_th * p_l + c_th * p_r, 1)
            p_l, p_r = np.roll(c_th * n_l + s_th * n_r, -1), np.roll(-s_th * n_l + c_th * n_r, 1)
            if step % stride == 0:
                prob = spinor_prob(p_l, p_r)
                x_means.append(float(np.sum(xs * prob)))
                if a == A_VALS[-1]: snaps.append(prob[win][::4])
        uerr = abs(float(np.sum(spinor_prob(p_l, p_r))) - 1.0)
        assert uerr < 1e-13
        xm_arr, lag_qca = np.array(x_means), float(x_flat[-1]) - float(x_means[-1])
        rms_errs.append(float(np.sqrt(np.mean((xm_arr - x_gr) ** 2))))
        shapiro_qcas.append(lag_qca); shapiro_errs.append(abs(lag_qca - shapiro_exact)); uerrs.append(uerr)
        if a == A_VALS[-1]: heatmap_arr, qca_traj_fine = np.column_stack(snaps), rlist(xm_arr, 4)
    rms_slope, lag_slope = log_slope(A_VALS, rms_errs), log_slope(A_VALS, shapiro_errs)
    assert rms_slope > 1.8 and lag_slope > 1.8
    return {
        "a_grav": a_grav, "w_grav": w_grav, "t_phys": t_phys, "shapiro_exact": shapiro_exact,
        "a_vals": A_VALS, "rms_errs": rms_errs, "shapiro_qcas": rlist(shapiro_qcas, 5),
        "shapiro_errs": shapiro_errs, "rms_slope": rms_slope, "lag_slope": lag_slope,
        "max_uerr": max(uerrs), "t_grid": rlist(t_grid, 2), "x_gr": rlist(x_gr, 4),
        "x_flat": rlist(x_flat, 4), "x_qca_fine": qca_traj_fine, "heatmap": heatmap_arr,
    }

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any], pc: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1160,
                 suptitle="Exp 25: 't Hooft Permutation CA vs QCA, 1+1D Dirac QCA & Curved Clock-Throttled Geodesics",
                 subtitle="Bell-CHSH Quantum Obstruction | Strict Lieb-Robinson & O(a²) Dirac Limit | Clock-Rate Gravity → GR Shapiro Delay")
    ax0 = Axes("(a) 't Hooft Classical CA vs QCA: Bell-CHSH Obstruction", "Superdeterministic Measurement-Independence Bias δ_SD",
               "Bell-CHSH Correlator S", xlim=(0.0, 0.5), ylim=(1.6, 4.2))
    ax0.plot(pa["deltas"], pa["s_sd"], color="amber", width=4, label="Superdeterministic 't Hooft CA: S = 2 + 4δ_SD")
    ax0.axhline(pa["s_lhv_max"], color="coral", dashed=True, label="Exhaustive 16-Strategy LHV Ceiling (S = 2.000)")
    ax0.axhline(pa["s_qca"], color="cyan", dashed=True, label=f"2-Qubit QCA Circuit (S = 2√2 = {pa['s_qca']:.3f})")
    ax0.axvline(pa["delta_tsirelson"], color="emerald", dashed=True, label=f"Min Superdeterminism Bias δ_SD = {pa['delta_tsirelson']:.4f}")
    ax0.scatter([pa["delta_tsirelson"]], [pa["s_qca"]], color="gold", marker="D", marker_size=9.5)
    ax0.legend_loc = "upper left"
    ax0.note(0.97, 0.25, f"16-state CA P: ||e^(-iH)−P||_F = {pa['embed_err']:.1e}\n||H−H†||_F = {pa['herm_err']:.1e} | QCA beats LHV by 41.4%", color="white", align="right")

    a_arr, err_b = np.array(A_VALS), np.array(pb["l2_errs"])
    ax1 = Axes("(b) 1+1D Dirac QCA Continuum Convergence & Light-Cone", "Lattice Spacing a   (Fixed L=32, m=0.6, T=4.0)",
               "2-Spinor State Error ||ψ_QCA − ψ_Dirac||₂", xlog=True, ylog=True, xlim=(0.045, 1.05), ylim=(4e-4, 0.16))
    ax1.plot(a_arr, err_b, color="cyan", width=4, marker="o", marker_size=8.5, label=f"Strang Dirac QCA L₂ Error (slope = {pb['conv_slope']:.2f})")
    ax1.plot(a_arr, err_b[-1] * (a_arr / a_arr[-1]) ** 2 * 1.45, color="amber", dashed=True, width=3, label="Reference O(a²) Convergence Slope = 2.00")
    ax1.plot(a_arr, pb["dens_errs"], color="emerald", width=3, marker="s", marker_size=7.0, label="Density L₁ Error ||ρ_QCA − ρ_Dirac||₁")
    ax1.legend_loc = "upper left"
    ax1.note(0.96, 0.19, f"Strict Lieb-Robinson (T={pb['t_lc']} ticks):\nP(|x−x₀| > T) = {pb['p_outside']:.1e} (exact 0!)\nMax Unitarity Err = {pb['max_uerr']:.1e}", color="emerald", align="right")

    ax2 = Axes("(c) Clock-Rate Gravity: QCA Wavepacket vs GR Geodesic", "Coordinate Time t   (Well Center x_M = 0, A = 0.45)",
               "Spatial Position x", xlim=(0.0, pc["t_phys"]), ylim=(-32.0, 32.0))
    hm = pc["heatmap"]
    ax2.imshow(np.sqrt(hm / max(float(np.max(hm)), 1e-30)), cmap="inferno", vmin=0.0, vmax=1.0, cbar_label="|ψ|")
    ax2.axhline(0.0, color="slate", dashed=True, label="Mass Well Center (c_eff = 0.55)")
    ax2.plot(pc["t_grid"], pc["x_flat"], color="emerald", dashed=True, width=3, label="Flat-Space Null Ray (c = 1)")
    ax2.plot(pc["t_grid"], pc["x_gr"], color="cyan", dashed=True, width=4, label="Exact Curved GR Geodesic dx/dt = c_eff(x)")
    ax2.legend_loc = "lower right"
    ax2.note(0.03, 0.94, f"GR Shapiro Delay Δt = {pc['shapiro_exact']:.3f}\nQCA (a=0.0625): Δt = {pc['shapiro_qcas'][-1]:.3f}\nUnitarity Err ≤ {pc['max_uerr']:.1e}", color="white")

    ax3 = Axes("(d) Curved QCA Convergence to Exact GR Geodesic", "Lattice Spacing a   (dt = 2a per 2-Tick Step)",
               "Residual Error vs Exact GR Geodesic", xlog=True, ylog=True, xlim=(0.045, 1.05), ylim=(6e-3, 12.0))
    ax3.plot(a_arr, pc["rms_errs"], color="cyan", width=4, marker="o", marker_size=8.5, label=f"Centroid RMS Err (slope = {pc['rms_slope']:.2f})")
    ax3.plot(a_arr, pc["shapiro_errs"], color="coral", width=4, marker="D", marker_size=8.0, label=f"Shapiro Delay Err (slope = {pc['lag_slope']:.2f})")
    ax3.plot(a_arr, pc["rms_errs"][-1] * (a_arr / a_arr[-1]) ** 2 * 0.52, color="amber", dashed=True, width=3, label="Reference O(a²) Scaling")
    ax3.legend_loc = "upper left"
    rel_lag = 100.0 * pc["shapiro_errs"][-1] / pc["shapiro_exact"]
    ax3.note(0.96, 0.19, f"At a = 0.0625:\nRMS(<x> − x_GR) = {pc['rms_errs'][-1]:.4f}\nShapiro Rel Err = {rel_lag:.2f}%", color="emerald", align="right")
    fig.axes = [[ax0, ax1], [ax2, ax3]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter()
    pa, pb, pc = run_part_a(), run_part_b(), run_part_c()
    make_plot(pa, pb, pc)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp25_qca_dirac_and_thooft_ca", "part_a_thooft_bell": pa, "part_b_dirac_qca": pb,
                   "part_c_curved_geodesics": {k: v for k, v in pc.items() if k != "heatmap"}}, fh, separators=(",", ":"))
    print(f"Exp 25 done in {time.perf_counter()-t0:.2f}s | A: embed={pa['embed_err']:.2e}, herm={pa['herm_err']:.2e}, LHV={pa['s_lhv_max']:.6f}, QCA={pa['s_qca']:.6f}, delta_SD={pa['delta_tsirelson']:.6f}")
    print(f"B: P_out={pb['p_outside']:.1e}, slope={pb['conv_slope']:.4f}, L2(a=0.0625)={pb['l2_errs'][-1]:.4e}, uerr={pb['max_uerr']:.2e}")
    print(f"C: Shapiro_GR={pc['shapiro_exact']:.6f}, QCA={pc['shapiro_qcas'][-1]:.6f}, err={pc['shapiro_errs'][-1]:.4e}, RMS={pc['rms_errs'][-1]:.4e}, slopes=({pc['rms_slope']:.3f},{pc['lag_slope']:.3f}), uerr={pc['max_uerr']:.2e}")

if __name__ == "__main__":
    main()
