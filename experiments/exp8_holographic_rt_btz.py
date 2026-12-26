"""Exp 8: Holographic Ryu-Takayanagi AdS_3 Geometry & Emergent BTZ Black Hole Horizon."""

from __future__ import annotations

import json
import math
import os
import sys
import time
from typing import Any, Dict, List, Tuple

import numpy as np
from PIL import Image, ImageDraw

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import (
    Axes, BG_FIG, FONT_SANS, FONT_SANS_BOLD, Figure, SPINE_COLOR,
    TEXT_MUTED, TITLE_ACCENT, _load_font,
)

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(REPO_ROOT, "plots", "exp8_holographic_rt_btz.png")
DATA_PATH = os.path.join(REPO_ROOT, "results", "exp8_data.json")


def rlist(arr: np.ndarray, d: int = 8) -> List[float]:
    return [round(float(v), d) for v in arr]


def chord_len(ells: np.ndarray, n: int) -> np.ndarray:
    return (n / math.pi) * np.sin(math.pi * ells / n)


def bin_ent(eigs: np.ndarray) -> float:
    e = np.clip(eigs, 1e-15, 1.0 - 1e-15)
    return float(-np.sum(e * np.log(e) + (1.0 - e) * np.log(1.0 - e)))


def corr_vac(n: int) -> np.ndarray:
    r = np.arange(n, dtype=np.float64)
    c = np.empty(n, dtype=np.float64)
    c[0] = 0.5
    c[1:] = np.sin(0.5 * math.pi * r[1:]) / (n * np.sin(math.pi * r[1:] / n))
    return c


def corr_thermal(n: int, beta: float) -> np.ndarray:
    k = 2.0 * math.pi * (np.arange(n, dtype=np.float64) + 0.5) / n
    occ = (np.cos(k) > 0.0).astype(np.float64) if math.isinf(beta) else 1.0 / (1.0 + np.exp(-beta * np.cos(k)))
    return (np.cos(np.arange(n, dtype=np.float64)[:, None] * k[None, :]) @ occ) / n


def subsys_ent(corr: np.ndarray, lmax: int) -> Tuple[np.ndarray, np.ndarray]:
    idx = np.arange(lmax)
    cm = corr[np.abs(idx[:, None] - idx[None, :])]
    return np.array([bin_ent(np.linalg.eigvalsh(cm[:l, :l])) for l in range(1, lmax + 1)]), cm


def tfim_ent(n: int, lmax: int) -> np.ndarray:
    m = np.arange(lmax, dtype=np.float64)
    gm = -1.0 / (n * np.sin(math.pi * (m[:, None] - m[None, :] + 0.5) / n))
    return np.array([bin_ent(0.5 * (1.0 + np.linalg.svd(gm[:l, :l], compute_uv=False))) for l in range(1, lmax + 1)])


def mod_energy_shift(c_vac: np.ndarray, c_b: np.ndarray, lmax: int) -> np.ndarray:
    dk = np.zeros(lmax, dtype=np.float64)
    for l in range(1, lmax + 1):
        w, v = np.linalg.eigh(c_vac[:l, :l])
        wc = np.clip(w, 1e-14, 1.0 - 1e-14)
        diff = np.einsum("ij,jk,ki->i", v.T, c_b[:l, :l] - c_vac[:l, :l], v)
        dk[l - 1] = float(np.sum(diff * np.log((1.0 - wc) / wc)))
    return dk


def run_part_a() -> Dict[str, Any]:
    sizes = [32, 64, 128, 256]
    per_n: Dict[str, Any] = {}
    ks_errs: List[float] = []
    for n in sizes:
        c0 = corr_vac(n)
        ent, _ = subsys_ent(c0, n // 2)
        ells = np.arange(1, n // 2 + 1)
        chord = chord_len(ells, n)
        sl, s0 = np.polyfit(np.log(chord[ells >= n // 8]), ent[ells >= n // 8], 1)
        dth = 2.0 * math.pi / n
        ext = np.concatenate(([0.0], ent, [ent[-2]]))
        omega = -(ext[ells + 1] - 2.0 * ext[ells] + ext[ells - 1]) / (dth ** 2)
        theta = ells * dth
        om_ex = 1.0 / (12.0 * np.sin(0.5 * theta) ** 2)
        km = ells >= n // 4
        rel_l2 = float(np.linalg.norm(omega[km] - om_ex[km]) / np.linalg.norm(om_ex[km]))
        ks_errs.append(rel_l2)
        per_n[str(n)] = {
            "N": n, "c_fit": float(3.0 * sl), "s0": float(s0),
            "max_corr_diff": float(np.max(np.abs(c0 - corr_thermal(n, math.inf)))),
            "ks_l2_rel_error": rel_l2, "ells": ells.tolist(), "chord": rlist(chord, 6),
            "S": rlist(ent), "theta": rlist(theta, 6), "omega_lat": rlist(omega),
        }
    n_ref = 256
    si = tfim_ent(n_ref, n_ref // 2)
    mr = np.arange(1, n_ref // 2 + 1) >= n_ref // 8
    sli, s0i = np.polyfit(np.log(np.array(per_n[str(n_ref)]["chord"])[mr]), si[mr], 1)
    return {
        "sizes": sizes, "per_N": per_n, "ks_l2_errors": ks_errs,
        "ks_convergence_slope": float(np.polyfit(np.log(sizes), np.log(ks_errs), 1)[0]),
        "ising_N256": {
            "c_fit": float(3.0 * sli), "s0": float(s0i),
            "half_dirac_c_fit": float(0.5 * per_n[str(n_ref)]["c_fit"]),
            "ising_minus_half_dirac": float(np.mean(si[mr] - 0.5 * np.array(per_n[str(n_ref)]["S"])[mr])),
            "exact_ln2_over_6": float(math.log(2.0) / 6.0), "S": rlist(si),
        },
    }


def run_part_b() -> Dict[str, Any]:
    n, lmax, betas = 192, 70, [6.0, 10.0, 16.0, 28.0]
    ells = np.arange(1, lmax + 1, dtype=np.float64)
    s_inf, c_vac = subsys_ent(corr_vac(n), lmax)
    s0_vac = float(np.mean(s_inf[ells >= 20] - (1.0 / 3.0) * np.log(chord_len(ells[ells >= 20], n))))
    thermal: Dict[str, Any] = {}
    for beta in betas:
        sb, cb = subsys_ent(corr_thermal(n, beta), lmax)
        sbtz = (1.0 / 3.0) * np.log((beta / math.pi) * np.sinh(math.pi * ells / beta)) + s0_vac
        m4, s_bh_ex = ells >= 4, math.pi / (3.0 * beta)
        s_bh_fit = float(np.polyfit(ells[ells >= 45], sb[ells >= 45], 1)[0])
        ds, dk = sb - s_inf, mod_energy_shift(c_vac, cb, 20)
        lo, hi = (5, 10) if beta >= 20 else (3, 8)
        mfl = (ells >= lo) & (ells <= hi)
        thermal[str(int(beta))] = {
            "beta": beta, "S": rlist(sb), "S_btz": rlist(sbtz), "dS": rlist(ds), "dK_1_20": rlist(dk),
            "btz_rel_rms": float(np.sqrt(np.mean(((sb[m4] - sbtz[m4]) / sbtz[m4]) ** 2))),
            "btz_max_abs": float(np.max(np.abs(sb[m4] - sbtz[m4]))),
            "s_bh_extracted": s_bh_fit, "s_bh_exact": s_bh_ex, "s_bh_rel_err": abs(s_bh_fit - s_bh_ex) / s_bh_ex,
            "first_law_window": [lo, hi],
            "first_law_slope": float(np.polyfit(np.log(ells[mfl]), np.log(ds[mfl]), 1)[0]),
            "first_law_prefactor_ratio": float(np.mean(ds[mfl] / ((math.pi ** 2 / (18.0 * beta ** 2)) * (ells[mfl] ** 2)))),
            "dS_over_dK_ratio": float(np.mean(ds[:20][mfl[:20]] / dk[mfl[:20]])),
        }
    return {
        "N": n, "lmax": lmax, "ells": ells.astype(int).tolist(), "s0_vacuum": s0_vac,
        "S_inf": rlist(s_inf), "betas": [int(b) for b in betas], "thermal": thermal,
    }


def save_with_insets(
    fig: Figure, insets: List[Tuple[Tuple[int, int], Tuple[float, float, float, float], Axes]], path: str
) -> None:
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    w, h = fig.width * fig.scale, fig.height * fig.scale
    img = Image.new("RGB", (w, h), BG_FIG)
    draw = ImageDraw.Draw(img)
    for txt, fnt, y, col in ((fig.suptitle, _load_font(FONT_SANS_BOLD, 40), 22, TITLE_ACCENT),
                             (fig.subtitle, _load_font(FONT_SANS, 24), 74, TEXT_MUTED)):
        draw.text(((w - draw.textlength(txt, font=fnt)) / 2, y), txt, fill=col, font=fnt)
    top, mx, mb = 114, 24, 22
    cw, ch = (w - 2 * mx) // fig.ncols, (h - top - mb) // fig.nrows
    for r in range(fig.nrows):
        for c in range(fig.ncols):
            fig.axes[r][c].render(img, (mx + c * cw, top + r * ch, mx + (c + 1) * cw, top + (r + 1) * ch))
    for (r, c), (fx0, fy0, fx1, fy1), iax in insets:
        px0, py0 = mx + c * cw + 128, top + r * ch + 62
        pw, ph = cw - 164, ch - 154
        box = (int(px0 + fx0 * pw), int(py0 + fy0 * ph), int(px0 + fx1 * pw), int(py0 + fy1 * ph))
        draw.rounded_rectangle(box, radius=12, fill=BG_FIG, outline=SPINE_COLOR, width=3)
        iax.render(img, (box[0] + 4, box[1] + 4, box[2] - 4, box[3] - 4))
    img.resize((fig.width, fig.height), resample=Image.LANCZOS).save(path, format="PNG", optimize=True)


def make_plot(pa: Dict[str, Any], pb: Dict[str, Any]) -> None:
    fig = Figure(
        2, 2, width=1640, height=1160,
        suptitle="Exp 8: Holographic Ryu-Takayanagi AdS₃ Bulk & Emergent BTZ Black Hole",
        subtitle="1D Critical Free-Fermion / Ising CFT → Hyperbolic H² Kinematic Space & Horizon (Evading Weinberg-Witten)",
    )
    d256, d32 = pa["per_N"]["256"], pa["per_N"]["32"]
    ch, sd, si = np.array(d256["chord"]), np.array(d256["S"]), np.array(pa["ising_N256"]["S"])
    isub = np.unique(np.round(np.geomspace(1, len(ch), 22)).astype(int)) - 1
    cg = np.geomspace(1.0, float(ch[-1]), 160)

    ax0 = Axes("(a) Vacuum CFT Entanglement vs RT Geodesic", "Chord Length (N/π) sin(πℓ/N)", "Entanglement Entropy S(ℓ)", xlog=True, xlim=(0.85, 115.0), ylim=(0.35, 2.55))
    ax0.legend_loc = "upper left"
    ax0.plot(cg, (1.0 / 3.0) * np.log(cg) + d256["s0"], color="amber", width=4, label="Exact RT (c=1): (1/3)ln(L_c)+s₀")
    ax0.scatter(ch[isub], sd[isub], color="cyan", marker="o", marker_size=7.0, label=f"Dirac N=256 (c_fit={d256['c_fit']:.4f})")
    ax0.plot(cg, (1.0 / 6.0) * np.log(cg) + pa["ising_N256"]["s0"], color="coral", dashed=True, width=4, label="Exact RT (c=1/2): (1/6)ln(L_c)+s₀")
    ax0.scatter(ch[isub], si[isub], color="emerald", marker="s", marker_size=6.5, label=f"Ising N=256 (c_fit={pa['ising_N256']['c_fit']:.4f})")
    ax0.note(0.96, 0.22, f"c_fit: {d32['c_fit']:.4f} (N=32) → {d256['c_fit']:.4f} (N=256)\ns₀ = {d256['s0']:.4f} | max|ΔC| = {d256['max_corr_diff']:.1e}", align="right")

    ax1 = Axes("(b) Bulk H² Kinematic Space Crofton Measure ω(θ)", "Boundary Opening Angle θ = 2πℓ/N (rad)", "Crofton Density ω(θ) = -∂²S/∂θ²", ylog=True, xlim=(0.12, 3.28), ylim=(0.045, 22.0))
    ax1.legend_loc = "lower left"
    tg = np.linspace(0.22, math.pi, 200)
    ax1.plot(tg, 1.0 / (12.0 * np.sin(0.5 * tg) ** 2), color="amber", width=4, label="Exact H²: c / [12 sin²(θ/2)]")
    th256, om256 = np.array(d256["theta"]), np.array(d256["omega_lat"])
    s256 = np.unique(np.round(np.geomspace(9, len(th256), 24)).astype(int)) - 1
    ax1.scatter(th256[s256], om256[s256], color="cyan", marker="o", marker_size=7.0, label="Lattice ω_lat (N=256)")
    ax1.scatter(np.array(d32["theta"])[2:], np.array(d32["omega_lat"])[2:], color="coral", marker="^", marker_size=6.5, label="Lattice ω_lat (N=32)")
    ins1 = Axes(f"O(N⁻²) Error (slope {pa['ks_convergence_slope']:.2f})", "Size N", "L₂ Error", xlog=True, ylog=True, xlim=(24, 340), ylim=(5e-5, 2e-2))
    ins1.show_legend = False
    ns, er = np.array(pa["sizes"], dtype=np.float64), np.array(pa["ks_l2_errors"], dtype=np.float64)
    ins1.plot(ns, er[-1] * (ns / 256.0) ** (-2.0), color="slate", dashed=True, width=3)
    ins1.plot(ns, er, color="emerald", marker="o", marker_size=6.5, width=4)

    eb = np.array(pb["ells"], dtype=np.float64)
    sb_idx, cols = np.arange(0, len(eb), 4), {"6": "coral", "10": "amber", "16": "emerald", "28": "violet"}
    ax2 = Axes("(c) Thermal State → Emergent BTZ Black Hole (N=192)", "Subsystem Interval Length ℓ", "Entanglement Entropy S_β(ℓ)", xlim=(0.0, 73.0), ylim=(0.2, 17.8))
    ax2.legend_loc = "upper left"
    for bk in ["6", "10", "16", "28"]:
        td, col = pb["thermal"][bk], cols[bk]
        ax2.plot(eb, td["S_btz"], color=col, dashed=True, width=3)
        ax2.scatter(eb[sb_idx], np.array(td["S"])[sb_idx], color=col, marker="o", marker_size=6.0, label=f"β={bk} (RMS={100*td['btz_rel_rms']:.2f}%)")
    ax2.plot(eb, (1.0 / 3.0) * np.log(chord_len(eb, 192)) + pb["s0_vacuum"], color="cyan", dashed=True, width=3)
    ax2.scatter(eb[sb_idx], np.array(pb["S_inf"])[sb_idx], color="cyan", marker="s", marker_size=5.5, label="β=∞ Vacuum AdS₃")
    ax2.note(0.64, 0.93, "Dashed: 0-param BTZ RT\n(1/3)ln[(β/π)sinh(πL/β)]+s₀", align="center")

    ax3 = Axes("(d) Holographic First Law ΔS(ℓ) ∝ ℓ² & Horizon s_BH", "Subsystem Interval Length ℓ", "Thermal Excess ΔS(ℓ) = S_β - S_∞", xlog=True, ylog=True, xlim=(1.7, 36.0), ylim=(3.5e-4, 22.0))
    ax3.legend_loc = "upper left"
    lfl = eb[1:32]
    for bk, mk in [("10", "^"), ("16", "s"), ("28", "o")]:
        td, col = pb["thermal"][bk], cols[bk]
        ax3.plot(lfl, (math.pi ** 2 / (18.0 * td["beta"] ** 2)) * (lfl ** 2), color=col, dashed=True, width=3)
        ax3.scatter(lfl[::2], np.array(td["dS"])[1:32:2], color=col, marker=mk, marker_size=6.5, label=f"β={bk} (slope={td['first_law_slope']:.2f})")
    ax3.note(0.03, 0.70, f"Dashed: (π²/18β²)L²\nΔS/ΔK (β=28) = {pb['thermal']['28']['dS_over_dK_ratio']:.3f}", align="left")
    ins2 = Axes("BTZ Horizon s_BH vs π/(3β)", "Temp T = 1/β", "s_BH", xlim=(0.015, 0.19), ylim=(0.0, 0.22))
    ins2.show_legend = False
    tgr = np.linspace(0.02, 0.18, 80)
    ins2.plot(tgr, (math.pi / 3.0) * tgr, color="cyan", dashed=True, width=3)
    ins2.scatter([1.0 / pb["thermal"][k]["beta"] for k in ["28", "16", "10", "6"]], [pb["thermal"][k]["s_bh_extracted"] for k in ["28", "16", "10", "6"]], color="coral", marker="o", marker_size=6.5)

    fig.axes = [[ax0, ax1], [ax2, ax3]]
    save_with_insets(fig, [((0, 1), (0.48, 0.04, 0.97, 0.56), ins1), ((1, 1), (0.49, 0.51, 0.98, 0.98), ins2)], PLOT_PATH)


def main() -> None:
    t0 = time.perf_counter()
    pa, pb = run_part_a(), run_part_b()
    make_plot(pa, pb)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp8_holographic_rt_btz", "part_a": pa, "part_b": pb}, fh, separators=(",", ":"))
    print(f"Exp 8 done in {time.perf_counter()-t0:.2f}s | c_fit(256)={pa['per_N']['256']['c_fit']:.6f} | Ising={pa['ising_N256']['c_fit']:.6f} | KS slope={pa['ks_convergence_slope']:.4f}")
    for bk in ["6", "10", "16", "28"]:
        td = pb["thermal"][bk]
        print(f"beta={bk:>2}: BTZ_RMS={td['btz_rel_rms']:.4e} | s_BH={td['s_bh_extracted']:.5f}/{td['s_bh_exact']:.5f} ({100*td['s_bh_rel_err']:.2f}%) | 1stLaw={td['first_law_slope']:.4f} | dS/dK={td['dS_over_dK_ratio']:.4f}")


if __name__ == "__main__":
    main()
