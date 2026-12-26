"""Exp 11: Lorentzian Causal Sets — Emergent Proper Time, Myrheim-Meyer Dimension & Benincasa-Dowker Action."""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import json, math, os, sys, time
from typing import Any, Dict, List, Tuple
import numpy as np
from PIL import Image, ImageDraw
from scipy import sparse
from scipy.optimize import brentq
from scipy.special import gamma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, BG_FIG, FONT_SANS, FONT_SANS_BOLD, Figure, SPINE_COLOR, TEXT_MUTED, TITLE_ACCENT, _load_font

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(REPO_ROOT, "plots", "exp11_causal_set_lorentzian_gr.png")
DATA_PATH = os.path.join(REPO_ROOT, "results", "exp11_data.json")


def rlist(arr: Any, d: int = 6) -> List[float]: return [round(float(v), d) for v in arr]
def mm_f(dim: float) -> float: return float(gamma(dim + 1.0) * gamma(0.5 * dim) / (2.0 * gamma(1.5 * dim)))
def exact_vol_2d(curv_r: float) -> float: return 0.5 if abs(curv_r) < 1e-12 else (16.0 / curv_r) * math.atanh(curv_r / 32.0)


def myrheim_meyer_dim(causal: np.ndarray) -> Tuple[float, float]:
    n = causal.shape[0]
    r_ord = 2.0 * float(np.count_nonzero(causal)) / (n * (n - 1))
    return float(brentq(lambda d: mm_f(d) - r_ord, 1.0, 10.0)), r_ord


def longest_chain_dag(causal: np.ndarray) -> int:
    n = causal.shape[0]
    if n == 0:
        return 0
    order = np.argsort(causal.sum(axis=0))
    cst = np.ascontiguousarray(causal[np.ix_(order, order)].T)
    dp = np.ones(n, dtype=np.int32)
    for j in range(1, n):
        preds = np.flatnonzero(cst[j, :j])
        if preds.size:
            dp[j] = int(dp[preds].max()) + 1
    return int(dp.max())


def sprinkle_flat(n: int, dim: int, rng: np.random.Generator) -> Tuple[np.ndarray, np.ndarray]:
    if dim == 2:
        h = 0.5 / math.sqrt(2.0)
        u, v = rng.uniform(-h, h, n), rng.uniform(-h, h, n)
        return (u[:, None] < u[None, :]) & (v[:, None] < v[None, :]), np.column_stack([(u + v) / math.sqrt(2.0), (v - u) / math.sqrt(2.0)])
    rt = 0.5 * (rng.random(n) ** (1.0 / dim))
    t = rng.choice([-1.0, 1.0], size=n) * (0.5 - rt)
    g = rng.normal(size=(n, dim - 1))
    x = (g / np.linalg.norm(g, axis=1, keepdims=True)) * (rt * (rng.random(n) ** (1.0 / (dim - 1))))[:, None]
    dt, x2 = t[None, :] - t[:, None], np.sum(x * x, axis=1)
    return (dt > 0.0) & (dt * dt > x2[:, None] + x2[None, :] - 2.0 * (x @ x.T)), np.column_stack([t, x])


def sprinkle_2d_curved(n: int, curv_r: float, rng: np.random.Generator) -> np.ndarray:
    c, max_w = curv_r / 8.0, (1.0 - abs(curv_r / 8.0) * 0.25) ** (-2)
    us, vs, got = [], [], 0
    while got < n:
        b = max(int((n - got) * 1.4), 64)
        u, v = rng.uniform(-0.5, 0.5, b), rng.uniform(-0.5, 0.5, b)
        acc = rng.uniform(0.0, max_w, b) < (1.0 - c * u * v) ** (-2)
        us.append(u[acc])
        vs.append(v[acc])
        got += int(acc.sum())
    u, v = np.concatenate(us)[:n], np.concatenate(vs)[:n]
    return (u[:, None] < u[None, :]) & (v[:, None] < v[None, :])


def bd_interval_counts(causal: np.ndarray) -> np.ndarray:
    n = causal.shape[0]
    if n <= 900:
        cs = sparse.csr_matrix(causal, dtype=np.int32)
        im = cs @ cs
        cnt = np.bincount(im.data, minlength=n)
        cnt[0] = cs.nnz - im.nnz
        return cnt
    order = np.argsort(causal.sum(axis=0))
    cs = causal[np.ix_(order, order)]
    pad = ((n + 63) // 64) * 64 - n
    cp = np.pad(cs, ((0, 0), (0, pad))) if pad else cs
    cpt = np.pad(np.ascontiguousarray(cs.T), ((0, 0), (0, pad))) if pad else np.ascontiguousarray(cs.T)
    fut_u, past_u = np.ascontiguousarray(np.packbits(cp, axis=1)).view(np.uint64), np.ascontiguousarray(np.packbits(cpt, axis=1)).view(np.uint64)
    m1, m2, m4, h01 = map(np.uint64, (0x5555555555555555, 0x3333333333333333, 0x0F0F0F0F0F0F0F0F, 0x0101010101010101))
    chunks: List[np.ndarray] = []
    for i in range(n):
        js = np.flatnonzero(cs[i, i + 1:]) + (i + 1)
        if js.size:
            w0, w1 = i // 64, (int(js[-1]) // 64) + 1
            x = fut_u[i, w0:w1] & past_u[js, w0:w1]
            x -= (x >> np.uint64(1)) & m1
            x = (x & m2) + ((x >> np.uint64(2)) & m2)
            x = (((x + (x >> np.uint64(4))) & m4) * h01) >> np.uint64(56)
            chunks.append(x.sum(axis=1, dtype=np.int32))
    return np.bincount(np.concatenate(chunks), minlength=n) if chunks else np.zeros(n, dtype=np.int64)


def bd_action_2d(n: int, counts: np.ndarray, eps: float) -> float:
    if eps >= 1.0 - 1e-12:
        return 2.0 * (n - 2.0 * float(counts[0]) + 4.0 * float(counts[1]) - 2.0 * float(counts[2]))
    idx, q = np.arange(len(counts), dtype=np.float64), 1.0 - eps
    f2 = q ** idx
    if len(idx) > 1:
        f2[1:] -= 2.0 * eps * idx[1:] * (q ** (idx[1:] - 1.0))
    if len(idx) > 2:
        f2[2:] += 0.5 * (eps ** 2) * idx[2:] * (idx[2:] - 1.0) * (q ** (idx[2:] - 2.0))
    return 2.0 * eps * (n - 2.0 * eps * float(np.dot(counts, f2)))


def continuum_smeared_bd(curv_r: float, alpha: float) -> float:
    gx, gw = np.polynomial.legendre.leggauss(14)
    t01, w01 = 0.5 * (gx + 1.0), 0.5 * gw
    u1, v1 = -0.5 + t01[:, None, None, None], -0.5 + t01[None, None, :, None]
    u2, v2 = u1 + (0.5 - u1) * t01[None, :, None, None], v1 + (0.5 - v1) * t01[None, None, None, :]
    w = w01[:, None, None, None] * (0.5 - u1) * w01[None, :, None, None] * w01[None, None, :, None] * (0.5 - v1) * w01[None, None, None, :]
    c, v_tot = curv_r / 8.0, exact_vol_2d(curv_r)
    if abs(c) < 1e-12:
        dv1, dv2, v12 = 0.5, 0.5, 0.5 * (u2 - u1) * (v2 - v1)
    else:
        dv1, dv2 = 0.5 * (1.0 - c * u1 * v1) ** (-2), 0.5 * (1.0 - c * u2 * v2) ** (-2)
        v12 = (1.0 / (2.0 * c)) * np.log(((1.0 - c * u1 * v2) * (1.0 - c * u2 * v1)) / ((1.0 - c * u1 * v1) * (1.0 - c * u2 * v2)))
    z = alpha * v12
    return 2.0 * alpha * v_tot - 4.0 * (alpha ** 2) * float(np.sum(w * dv1 * dv2 * np.exp(-z) * (1.0 - 2.0 * z + 0.5 * z * z)))


def _part_a_worker(args: Tuple[int, int]) -> Dict[str, Any]:
    dim, seed = args
    rng, ns, m_ens = np.random.default_rng(seed), [100, 250, 500, 1000, 2000], 12
    means, stds, errs, r_means, lm_m, lm_s = [], [], [], [], [], []
    for n in ns:
        ds, rs, lms = [], [], []
        for _ in range(m_ens):
            c, _ = sprinkle_flat(n, dim, rng)
            d_est, r_ord = myrheim_meyer_dim(c)
            ds.append(d_est)
            rs.append(r_ord)
            if dim == 2:
                lms.append(longest_chain_dag(c))
        means.append(float(np.mean(ds)))
        stds.append(float(np.std(ds, ddof=1)))
        errs.append(abs(means[-1] - dim))
        r_means.append(float(np.mean(rs)))
        if dim == 2:
            lm_m.append(float(np.mean(lms)) / math.sqrt(n))
            lm_s.append(float(np.std(lms, ddof=1)) / math.sqrt(n))
    taus, n_pair, m_pair = np.linspace(0.15, 0.95, 11), 2000, 5
    mat = np.zeros((m_pair, len(taus)), dtype=np.float64)
    for k in range(m_pair):
        _, coords = sprinkle_flat(n_pair, dim, rng)
        t_all, r_sp = coords[:, 0], np.linalg.norm(coords[:, 1:], axis=1)
        for ti, tau in enumerate(taus):
            h = 0.5 * float(tau)
            p_pt, q_pt = np.zeros((1, dim)), np.zeros((1, dim))
            p_pt[0, 0], q_pt[0, 0] = -h, h
            pts = np.vstack([p_pt, coords[(np.abs(t_all) + r_sp) < h], q_pt])
            dt, sp = pts[None, :, 0] - pts[:, None, 0], pts[:, 1:]
            x2 = np.sum(sp * sp, axis=1)
            cs = (dt > 0.0) & (dt * dt > x2[:, None] + x2[None, :] - 2.0 * (sp @ sp.T))
            inter = np.flatnonzero(cs[0] & cs[:, -1])
            mat[k, ti] = 1 + longest_chain_dag(cs[np.ix_(inter, inter)])
    mn, sd = mat.mean(axis=0), mat.std(axis=0, ddof=1)
    sl, ic = np.polyfit(taus, mn, 1)
    return {
        "mm": {"exact_D": dim, "exact_r_unordered": mm_f(float(dim)), "exact_r_directed": 0.5 * mm_f(float(dim)),
               "D_mean": rlist(means), "D_std": rlist(stds), "D_abs_err": rlist(errs), "r_mean": rlist(r_means),
               "std_convergence_slope": round(float(np.polyfit(np.log(ns), np.log(stds), 1)[0]), 4)},
        "bg2": {"N_grid": ns, "Lmax_over_sqrtN": rlist(lm_m, 5), "std_over_sqrtN": rlist(lm_s, 5), "vershik_kerov_exact": 2.0},
        "pairs": {"N": n_pair, "M_ens": m_pair, "taus": rlist(taus, 4), "Lmax_mean": rlist(mn, 4), "Lmax_std": rlist(sd, 4),
                  "pearson_r": round(float(np.corrcoef(taus, mn)[0, 1]), 6), "slope": round(float(sl), 4), "intercept": round(float(ic), 4)},
    }


def _bd_worker(args: Tuple[int, float, int, List[float]]) -> List[float]:
    n, curv_r, seed, eps_list = args
    cnt = bd_interval_counts(sprinkle_2d_curved(n, curv_r, np.random.default_rng(seed)))
    return [bd_action_2d(n, cnt, eps) for eps in eps_list]


def run_all() -> Tuple[Dict[str, Any], Dict[str, Any]]:
    ss = np.random.SeedSequence(42)
    a_seeds = [int(s.generate_state(1)[0]) for s in ss.spawn(2)]
    rs = [-3.0, -1.5, 0.0, 1.5, 3.0]
    exact_vols = [exact_vol_2d(r) for r in rs]
    exact_eh = [0.5 * r * v for r, v in zip(rs, exact_vols)]

    with ProcessPoolExecutor(max_workers=2) as pool:
        r2, r4 = list(pool.map(_part_a_worker, [(2, a_seeds[0]), (4, a_seeds[1])]))
        pa = {"N_grid": [100, 250, 500, 1000, 2000], "M_ens": 12, "myrheim_meyer": {"2": r2["mm"], "4": r4["mm"]},
              "brightwell_gregory_2d_scaling": r2["bg2"], "proper_time_pairs": {"2": r2["pairs"], "4": r4["pairs"]}}
        curved: Dict[str, Any] = {}
        uv_cache: Dict[int, np.ndarray] = {}
        for n, m_ens, eps_list in ((800, 28, [0.030, 0.080]), (1600, 12, [0.025, 0.050, 0.080])):
            all_eps = eps_list + [1.0, 1.2 / math.sqrt(n), 16.0 / n]
            jobs = [(n, r, int(s.generate_state(1)[0]), all_eps if r == 0.0 else eps_list) for r in rs for s in ss.spawn(m_ens)]
            out = list(pool.map(_bd_worker, jobs))
            uv_cache[n] = np.array([out[2 * m_ens + k][len(eps_list):] for k in range(m_ens)], dtype=np.float64)
            by_eps: Dict[str, Any] = {}
            for ei, eps in enumerate(eps_list):
                arr = np.array([[out[ri * m_ens + k][ei] for k in range(m_ens)] for ri in range(len(rs))], dtype=np.float64)
                means, stds = arr.mean(axis=1), arr.std(axis=1, ddof=1)
                ds_gb = means - 2.0
                sl, ic = np.polyfit(exact_eh, ds_gb, 1)
                by_eps[f"{eps:.3f}"] = {
                    "eps": eps, "eps_N": round(eps * n, 2), "S_mean": rlist(means, 4), "S_std": rlist(stds, 4),
                    "S_sem": rlist(stds / math.sqrt(m_ens), 4), "dS_minus_GB2": rlist(ds_gb, 4),
                    "S_flat_zero": round(float(means[2]), 4), "slope_vs_EH": round(float(sl), 4),
                    "intercept": round(float(ic), 4), "pearson_r": round(float(np.corrcoef(exact_eh, ds_gb)[0, 1]), 5),
                }
            curved[str(n)] = {"N": n, "M_ens": m_ens, "by_eps": by_eps}
        for n in (150, 300, 600):
            jobs = [(n, 0.0, int(s.generate_state(1)[0]), [1.0, 1.2 / math.sqrt(n), 16.0 / n]) for s in ss.spawn(16)]
            uv_cache[n] = np.array(list(pool.map(_bd_worker, jobs)), dtype=np.float64)

    c0 = continuum_smeared_bd(0.0, 80.0)
    uv_ns = [150, 300, 600, 800, 1600]
    uv_m, uv_s, me_m, me_s, lk_m, lk_s = [], [], [], [], [], []
    for n in uv_ns:
        for col, ml, slist in ((0, uv_m, uv_s), (1, me_m, me_s), (2, lk_m, lk_s)):
            ml.append(float(uv_cache[n][:, col].mean()))
            slist.append(float(uv_cache[n][:, col].std(ddof=1)))
    pb = {
        "R_values": rs, "exact_volumes": rlist(exact_vols, 6), "exact_half_RV": rlist(exact_eh, 5),
        "continuum_smeared_dS_epsN40": rlist([continuum_smeared_bd(r, 80.0) - c0 for r in rs], 5),
        "curved_action": curved,
        "sorkin_uv_audit": {
            "N_grid": uv_ns, "bare_eps1_mean": rlist(uv_m, 3), "bare_eps1_std": rlist(uv_s, 3),
            "meso_N_mhalf_mean": rlist(me_m, 4), "meso_N_mhalf_std": rlist(me_s, 4),
            "fixed_lk_N_m1_mean": rlist(lk_m, 4), "fixed_lk_N_m1_std": rlist(lk_s, 4),
            "slope_bare_uv": round(float(np.polyfit(np.log(uv_ns), np.log(uv_s), 1)[0]), 4),
            "slope_meso_N_mhalf": round(float(np.polyfit(np.log(uv_ns), np.log(me_s), 1)[0]), 4),
            "slope_fixed_lk": round(float(np.polyfit(np.log(uv_ns), np.log(lk_s), 1)[0]), 4),
            "suppression_ratio_N1600": round(uv_s[-1] / me_s[-1], 1),
        },
    }
    return pa, pb


def save_with_insets(fig: Figure, insets: List[Tuple[Tuple[int, int], Tuple[float, float, float, float], Axes]], path: str) -> None:
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    w, h = fig.width * fig.scale, fig.height * fig.scale
    img = Image.new("RGB", (w, h), BG_FIG)
    draw = ImageDraw.Draw(img)
    for txt, fnt, y, col in ((fig.suptitle, _load_font(FONT_SANS_BOLD, 38), 22, TITLE_ACCENT),
                             (fig.subtitle, _load_font(FONT_SANS, 23), 74, TEXT_MUTED)):
        draw.text(((w - draw.textlength(txt, font=fnt)) / 2, y), txt, fill=col, font=fnt)
    top, mx, mb = 114, 24, 22
    cw, ch = (w - 2 * mx) // fig.ncols, (h - top - mb) // fig.nrows
    for r in range(fig.nrows):
        for c in range(fig.ncols):
            fig.axes[r][c].render(img, (mx + c * cw, top + r * ch, mx + (c + 1) * cw, top + (r + 1) * ch))
    for (r, c), (fx0, fy0, fx1, fy1), iax in insets:
        px0, py0, pw, ph = mx + c * cw + 128, top + r * ch + 62, cw - 164, ch - 154
        box = (int(px0 + fx0 * pw), int(py0 + fy0 * ph), int(px0 + fx1 * pw), int(py0 + fy1 * ph))
        draw.rounded_rectangle(box, radius=12, fill=BG_FIG, outline=SPINE_COLOR, width=3)
        iax.render(img, (box[0] + 4, box[1] + 4, box[2] - 4, box[3] - 4))
    img.resize((fig.width, fig.height), resample=Image.LANCZOS).save(path, format="PNG", optimize=True)


def make_plot(pa: Dict[str, Any], pb: Dict[str, Any]) -> None:
    fig = Figure(
        2, 2, width=1640, height=1160,
        suptitle="Exp 11: Lorentzian Causal Sets — Dimension, Proper Time & Benincasa-Dowker Action",
        subtitle="Pure Discrete Causal Order (C, ≺) (Zero Coordinates) → Myrheim-Meyer D, Brightwell-Gregory τ, Curved ∫√(-g)R & Sorkin UV Audit",
    )
    ns = np.array(pa["N_grid"], dtype=np.float64)
    mm2, mm4 = pa["myrheim_meyer"]["2"], pa["myrheim_meyer"]["4"]
    d2m, d2s, d4m, d4s = map(np.array, (mm2["D_mean"], mm2["D_std"], mm4["D_mean"], mm4["D_std"]))

    ax0 = Axes("(a) Pure-Order Myrheim-Meyer Dimension D_MM(N)", "Causal Set Cardinality N", "Reconstructed Dimension D_MM", xlog=True, xlim=(75.0, 2700.0), ylim=(1.60, 4.45))
    ax0.legend_loc = "lower left"
    for yv, col in ((2.0, "cyan"), (4.0, "amber")):
        ax0.axhline(yv, color=col, dashed=True)
    ax0.fill_between(ns, d2m - d2s, d2m + d2s, color="cyan", alpha=50)
    ax0.fill_between(ns, d4m - d4s, d4m + d4s, color="amber", alpha=50)
    ax0.plot(ns, d4m, color="amber", marker="s", yerr=d4s, label=f"D=4: {d4m[-1]:.3f}±{d4s[-1]:.3f} (N=2k)")
    ax0.plot(ns, d2m, color="cyan", marker="o", yerr=d2s, label=f"D=2: {d2m[-1]:.3f}±{d2s[-1]:.3f} (N=2k)")
    ins0 = Axes(f"σ_D ~ N⁻¹/² ({mm2['std_convergence_slope']:.2f}, {mm4['std_convergence_slope']:.2f})", "N", "σ_D", xlog=True, ylog=True, xlim=(80.0, 2600.0), ylim=(0.012, 0.34))
    ins0.show_legend = False
    ins0.plot(ns, 0.14 * (ns / 100.0) ** (-0.5), color="slate", dashed=True, width=3)
    ins0.plot(ns, d4s, color="amber", marker="s", marker_size=5.5, width=3)
    ins0.plot(ns, d2s, color="cyan", marker="o", marker_size=5.5, width=3)

    p2, p4 = pa["proper_time_pairs"]["2"], pa["proper_time_pairs"]["4"]
    taus = np.array(p2["taus"])
    ax1 = Axes("(b) Pure-Order Longest-Chain Proper Time L_max(τ)", "Exact Lorentzian Proper Time τ(p, q)", "Longest Causal Chain L_max", xlim=(0.10, 1.02), ylim=(0.0, 94.0))
    ax1.legend_loc = "lower right"
    for pd, col, mk, tag in ((p2, "cyan", "o", "D=2"), (p4, "coral", "s", "D=4")):
        ax1.plot(taus, pd["slope"] * taus + pd["intercept"], color=col, dashed=True, width=3)
        ax1.plot(taus, pd["Lmax_mean"], color=col, marker=mk, yerr=pd["Lmax_std"], line=False, label=f"{tag} (r={pd['pearson_r']:.4f})")
    ins1 = Axes("D=2: L_max/√N → 2 (VK)", "N", "L_max/√N", xlog=True, xlim=(75.0, 2700.0), ylim=(1.55, 2.08))
    ins1.show_legend = False
    ins1.axhline(2.0, color="amber", dashed=True)
    ng = np.geomspace(100.0, 2000.0, 50)
    ins1.plot(ng, 2.0 - 1.771 * (ng ** (-1.0 / 3.0)), color="slate", dashed=True, width=3)
    ins1.plot(ns, pa["brightwell_gregory_2d_scaling"]["Lmax_over_sqrtN"], color="emerald", marker="o", marker_size=5.5, width=3)

    eh = np.array(pb["exact_half_RV"])
    c8, c16 = pb["curved_action"]["800"]["by_eps"]["0.030"], pb["curved_action"]["1600"]["by_eps"]["0.025"]
    ax2 = Axes("(c) Smeared Benincasa-Dowker Action vs Continuum (1/2)R·V", "Exact Continuum Einstein-Hilbert (1/2) R·V", "Discrete Excess S_BD(ε) - 2 (GB Joint)", xlim=(-0.92, 0.92), ylim=(-0.95, 1.12))
    ax2.legend_loc = "upper left"
    ax2.axvline(0.0, color="slate", dashed=True)
    ax2.axhline(0.0, color="slate", dashed=True)
    eg = np.linspace(-0.85, 0.85, 50)
    ax2.plot(eg, eg, color="amber", dashed=True, width=4, label="Exact Continuum: (1/2) R·V")
    ax2.plot(eh, pb["continuum_smeared_dS_epsN40"], color="violet", dashed=True, width=3, label="Exact Finite-ℓ_k (εN=40)")
    ax2.plot(eh, c8["dS_minus_GB2"], color="emerald", marker="s", yerr=c8["S_sem"], width=3, label=f"N=800, ε=0.030 (r={c8['pearson_r']:.3f})")
    ax2.plot(eh, c16["dS_minus_GB2"], color="cyan", marker="o", yerr=c16["S_sem"], width=4, label=f"N=1600, ε=0.025 (r={c16['pearson_r']:.3f})")
    ax2.note(0.96, 0.14, f"AdS (R<0) | Flat S_BD(0)={c16['S_flat_zero']:.2f}≈2 | dS (R>0)\nSlopes: {c8['slope_vs_EH']:.2f} (N=800), {c16['slope_vs_EH']:.2f} (N=1600)", align="right")

    uv = pb["sorkin_uv_audit"]
    un = np.array(uv["N_grid"], dtype=np.float64)
    ax3 = Axes("(d) Sorkin UV Fluctuation Barrier vs Mesoscopic Smearing", "Causal Set Cardinality N", "Action Fluctuation Std(S_BD)", xlog=True, ylog=True, xlim=(100.0, 2100.0), ylim=(0.06, 2200.0))
    ax3.legend_loc = "lower left"
    for key, pwr, col, mk, lbl in (
        ("bare_eps1_std", 0.5, "coral", "^", f"Bare UV ε=1 (slope={uv['slope_bare_uv']:+.2f}, ~N⁺¹/²)"),
        ("meso_N_mhalf_std", -0.25, "cyan", "o", f"Meso ε∝N⁻¹/² (slope={uv['slope_meso_N_mhalf']:+.2f}, ~N⁻¹/⁴)"),
        ("fixed_lk_N_m1_std", -1.0, "emerald", "s", f"Fixed ℓ_k ε∝N⁻¹ (slope={uv['slope_fixed_lk']:+.2f}, ~N⁻¹)"),
    ):
        ax3.plot(un, uv[key][0] * (un / un[0]) ** pwr, color=col, dashed=True, width=3)
        ax3.plot(un, uv[key], color=col, marker=mk, width=4, label=lbl)
    ax3.note(0.96, 0.56, f"N=1600 UV/Meso suppression:\n{uv['suppression_ratio_N1600']:.0f}× smaller Std(S_BD)", color="amber", align="right")

    fig.axes = [[ax0, ax1], [ax2, ax3]]
    save_with_insets(fig, [((0, 0), (0.48, 0.30, 0.96, 0.69), ins0), ((0, 1), (0.04, 0.04, 0.52, 0.46), ins1)], PLOT_PATH)


def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_all()
    make_plot(pa, pb)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp11_causal_set_lorentzian_gr", "part_a": pa, "part_b": pb}, fh, separators=(",", ":"))
    dt = time.perf_counter() - t0
    m2, m4 = pa["myrheim_meyer"]["2"], pa["myrheim_meyer"]["4"]
    p2, p4 = pa["proper_time_pairs"]["2"], pa["proper_time_pairs"]["4"]
    c8, c16 = pb["curved_action"]["800"]["by_eps"]["0.030"], pb["curved_action"]["1600"]["by_eps"]["0.025"]
    uv = pb["sorkin_uv_audit"]
    print(f"Exp 11 done in {dt:.2f}s | MM D=2:{m2['D_mean'][-1]:.4f}±{m2['D_std'][-1]:.4f} D=4:{m4['D_mean'][-1]:.4f}±{m4['D_std'][-1]:.4f}")
    print(f"BG Proper Time: D=2 r={p2['pearson_r']}, D=4 r={p4['pearson_r']}, Lmax/sqrt(2k)={pa['brightwell_gregory_2d_scaling']['Lmax_over_sqrtN'][-1]:.4f}")
    print(f"BD N=800(e=.030): S0={c8['S_flat_zero']} sl={c8['slope_vs_EH']} r={c8['pearson_r']} dS={c8['dS_minus_GB2']}")
    print(f"BD N=1600(e=.025): S0={c16['S_flat_zero']} sl={c16['slope_vs_EH']} r={c16['pearson_r']} dS={c16['dS_minus_GB2']}")
    print(f"Sorkin UV: bare={uv['slope_bare_uv']}, meso={uv['slope_meso_N_mhalf']}, lk={uv['slope_fixed_lk']}, ratio(1600)={uv['suppression_ratio_N1600']}x")


if __name__ == "__main__":
    main()
