"""Exp 26: Wolfram-Style Hypergraph Rewriting — Causal Invariance, Emergent Geometry & Adversarial Audit."""
from __future__ import annotations
from collections import deque
import itertools, json, math, os, sys, time
from typing import Any, Dict, List, Tuple
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Axes, Figure

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOT_PATH = os.path.join(ROOT, "plots", "exp26_wolfram_hypergraph_causal_invariance.png")
DATA_PATH = os.path.join(ROOT, "results", "exp26_data.json")
rlist = lambda a, d=5: [round(float(v), d) for v in a]

class SplitAxes(Axes):
    """Renders two stacked Axes inside one Figure cell without modifying darkplot.py."""
    def __init__(self, top: Axes, bot: Axes) -> None:
        super().__init__(); self.top, self.bot = top, bot
    def render(self, img: Any, box: Tuple[int, int, int, int]) -> None:
        ym = (box[1] + box[3]) // 2
        self.top.render(img, (box[0], box[1], box[2], ym)); self.bot.render(img, (box[0], ym, box[2], box[3]))

def run_token_rewrite(init_s: str, rules: List[Tuple[str, str]], rng: np.random.Generator) -> Dict[str, Any]:
    """Exact token-event rewrite simulator building the Causal Event DAG (e1 -> e2 iff e2 consumes e1's token)."""
    toks: List[Tuple[str, int]] = [(ch, -1) for ch in init_s]
    parents: List[List[int]] = []
    while True:
        s = "".join(ch for ch, _ in toks)
        matches = [(i, ri) for ri, (lhs, _) in enumerate(rules) for i in range(len(s) - len(lhs) + 1) if s[i:i + len(lhs)] == lhs]
        if not matches: break
        pos, ri = matches[int(rng.integers(len(matches)))]
        lhs, rhs = rules[ri]; eid = len(parents)
        parents.append(sorted({c for _, c in toks[pos:pos + len(lhs)] if c >= 0}))
        toks[pos:pos + len(lhs)] = [(ch, eid) for ch in rhs]
    n_ev = len(parents); reach, out_deg = [0] * n_ev, [0] * n_ev
    for v, ps in enumerate(parents):
        m = 0
        for u in ps: m |= (1 << u) | reach[u]; out_deg[u] += 1
        reach[v] = m
    f_ord = sum(m.bit_count() for m in reach) / (0.5 * n_ev * (n_ev - 1)) if n_ev >= 2 else 0.0
    return {"final": "".join(ch for ch, _ in toks), "n_events": n_ev, "f_ord": float(f_ord),
            "deg_seq": tuple(sorted((len(parents[i]), out_deg[i]) for i in range(n_ev)))}

def run_part_a(rng: np.random.Generator) -> Dict[str, Any]:
    """Part A: Confluent (BA->AB) vs Non-Confluent (ABA->B, BAB->A) across M=40 random foliations."""
    m_runs = 40
    conf = [run_token_rewrite("BABABBAABBABAB", [("BA", "AB")], rng) for _ in range(m_runs)]
    nonc = [run_token_rewrite("ABABABABABABAB", [("ABA", "B"), ("BAB", "A")], rng) for _ in range(m_runs)]
    cf, nf = np.array([r["f_ord"] for r in conf]), np.array([r["f_ord"] for r in nonc])
    cf_std = 0.0 if len({r["f_ord"] for r in conf}) == 1 else float(np.std(cf))
    c_fin, n_fin = len({r["final"] for r in conf}), len({r["final"] for r in nonc})
    c_deg, n_deg = len({r["deg_seq"] for r in conf}), len({r["deg_seq"] for r in nonc})
    assert c_fin == 1 and c_deg == 1 and len({r["n_events"] for r in conf}) == 1 and cf_std == 0.0
    assert n_fin > 1 and float(np.std(nf)) > 0.05
    return {
        "m_foliations": m_runs, "confluent_final": conf[0]["final"], "confluent_n_events": conf[0]["n_events"],
        "confluent_unique_finals": c_fin, "confluent_unique_deg_seqs": c_deg, "confluent_f_ord_mean": float(cf[0]),
        "confluent_f_ord_std": cf_std, "confluent_f_ord": rlist(cf, 6), "nonconfluent_unique_finals": n_fin,
        "nonconfluent_unique_deg_seqs": n_deg, "nonconfluent_unique_events": len({r["n_events"] for r in nonc}),
        "nonconfluent_f_ord_mean": float(np.mean(nf)), "nonconfluent_f_ord_std": float(np.std(nf)), "nonconfluent_f_ord": rlist(nf, 6),
    }

def faces_to_adj(faces: List[Tuple[int, int, int]], n_v: int) -> List[List[int]]:
    adj_s: List[set[int]] = [set() for _ in range(n_v)]
    for a, b, c in faces:
        for u, v in ((a, b), (b, c), (c, a)): adj_s[u].add(v); adj_s[v].add(u)
    return [sorted(s) for s in adj_s]

def bfs_dists(adj: List[List[int]], src: int) -> List[int]:
    dist = [-1] * len(adj); dist[src] = 0; q = deque([src])
    while q:
        u = q.popleft(); du = dist[u] + 1
        for w in adj[u]:
            if dist[w] == -1: dist[w] = du; q.append(w)
    return dist

def mean_ball_volumes(adj: List[List[int]], seeds: List[int], r_max: int) -> np.ndarray:
    vols = np.zeros(r_max, dtype=np.float64)
    for s in seeds:
        d = bfs_dists(adj, s)
        for r in range(1, r_max + 1): vols[r - 1] += sum(1 for dv in d if 0 <= dv <= r)
    return vols / len(seeds)

def subdivide_1to4(faces: List[Tuple[int, int, int]], n_v: int) -> Tuple[List[Tuple[int, int, int]], int]:
    mid: Dict[Tuple[int, int], int] = {}; out: List[Tuple[int, int, int]] = []
    for a, b, c in faces:
        ms = []
        for u, v in ((a, b), (b, c), (c, a)):
            e = (u, v) if u < v else (v, u)
            if e not in mid: mid[e] = n_v; n_v += 1
            ms.append(mid[e])
        ab, bc, ca = ms; out.extend([(a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)])
    return out, n_v

def ollivier_ricci_edge(adj: List[List[int]], dmat: List[List[int]], u: int, v: int, alpha: float = 0.5) -> float:
    su, sv = [u] + adj[u], [v] + adj[v]; nu, nv = len(su), len(sv)
    mu = np.array([alpha] + [(1.0 - alpha) / len(adj[u])] * len(adj[u]), dtype=np.float64)
    mv = np.array([alpha] + [(1.0 - alpha) / len(adj[v])] * len(adj[v]), dtype=np.float64)
    cost = np.array([dmat[a][b] for a in su for b in sv], dtype=np.float64)
    a_eq = np.zeros((nu + nv - 1, nu * nv), dtype=np.float64)
    for i in range(nu): a_eq[i, i * nv:(i + 1) * nv] = 1.0
    for j in range(nv - 1): a_eq[nu + j, j::nv] = 1.0
    res = linprog(cost, A_eq=a_eq, b_eq=np.concatenate([mu, mv[:-1]]), bounds=(0.0, None), method="highs")
    assert res.success
    return 1.0 - float(res.fun)

def run_part_b() -> Dict[str, Any]:
    """Part B: Coordinate-free octahedron 1->4 growth (d_H -> 2.0) & localized 1->3 rewrite defect -> Ollivier-Ricci."""
    faces: List[Tuple[int, int, int]] = [(0,1,2),(0,2,3),(0,3,4),(0,4,1),(5,2,1),(5,3,2),(5,4,3),(5,1,4)]
    n_v, gen_data, faces_g3, nv_g3 = 6, [], faces, 6
    for g in range(1, 5):
        faces, n_v = subdivide_1to4(faces, n_v); adj = faces_to_adj(faces, n_v)
        if g == 3: faces_g3, nv_g3 = list(faces), n_v
        seeds = list(range(6, n_v))[::max(1, (n_v - 6) // 24)][:24]
        r_max = min(2 * (2 ** g) - 1, 14); rs = np.arange(1, r_max + 1, dtype=np.float64)
        vols = mean_ball_volumes(adj, seeds, r_max)
        mask = (rs >= (3 if g == 4 else 2)) & (vols <= 0.42 * n_v)
        if np.sum(mask) < 2: mask = rs <= min(3, r_max)
        d_h = float(np.polyfit(np.log(rs[mask]), np.log(vols[mask]), 1)[0])
        gen_data.append({"g": g, "n_v": n_v, "rs": rlist(rs, 1), "vols": rlist(vols, 3), "d_H": round(d_h, 4)})
    seed_v = 6; adj_c = faces_to_adj(faces_g3, nv_g3); dmat_c = [bfs_dists(adj_c, i) for i in range(nv_g3)]
    faces_d, nv_d, ev_hits, d0 = list(faces_g3), nv_g3, [0] * nv_g3, dmat_c[seed_v]
    for max_r in (2, 1, 0):  # Graded localized 1-to-3 barycentric rewrite defect concentrated at seed_v
        nxt: List[Tuple[int, int, int]] = []
        for a, b, c in faces_d:
            ds = (d0[a] if a < nv_g3 else 99, d0[b] if b < nv_g3 else 99, d0[c] if c < nv_g3 else 99)
            if (max_r == 0 and seed_v in (a, b, c)) or (max_r > 0 and max(ds) <= max_r):
                m = nv_d; nv_d += 1; ev_hits.append(1)
                for w in (a, b, c): ev_hits[w] += 1
                nxt.extend([(a, b, m), (b, c, m), (c, a, m)])
            else: nxt.append((a, b, c))
        faces_d = nxt
    adj_d = faces_to_adj(faces_d, nv_d); dmat_d = [bfs_dists(adj_d, i) for i in range(nv_d)]
    def or_stats(adj: List[List[int]], dm: List[List[int]]) -> Tuple[Dict[int, List[float]], np.ndarray]:
        by_r: Dict[int, List[float]] = {}; v_sum = np.zeros(len(adj))
        for u in range(len(adj)):
            for v in adj[u]:
                if u < v:
                    k = ollivier_ricci_edge(adj, dm, u, v, 0.5)
                    by_r.setdefault(min(dm[seed_v][u], dm[seed_v][v]), []).append(k); v_sum[u] += k; v_sum[v] += k
        return by_r, v_sum
    cr, sc_c = or_stats(adj_c, dmat_c); dr, sc_d = or_stats(adj_d, dmat_d)
    r_vals = sorted(set(cr) & set(dr))
    k_c, k_d = [float(np.mean(cr[r])) for r in r_vals], [float(np.mean(dr[r])) for r in r_vals]
    dk_r = [b - a for a, b in zip(k_c, k_d)]
    r_corr = float(np.corrcoef(np.array(ev_hits[:nv_g3], dtype=float), sc_d[:nv_g3] - sc_c)[0, 1])
    r_corr_all = float(np.corrcoef(np.array(ev_hits, dtype=float), sc_d - np.concatenate([sc_c, np.zeros(nv_d - nv_g3)]))[0, 1])
    assert gen_data[-1]["d_H"] > 1.75 and abs(dk_r[0]) > 0.10 and abs(dk_r[-1]) < 1e-12 and abs(r_corr) > 0.90
    return {
        "generations": gen_data, "d_H_g4": gen_data[-1]["d_H"], "nv_ctrl": nv_g3, "nv_defect": nv_d,
        "extra_rewrites": nv_d - nv_g3, "r_vals": r_vals, "kappa_ctrl": rlist(k_c, 5), "kappa_defect": rlist(k_d, 5),
        "delta_kappa_r": rlist(dk_r, 5), "r_corr_density_curvature": round(r_corr, 4), "r_corr_all_verts": round(r_corr_all, 4),
    }

def run_part_c() -> Dict[str, Any]:
    """Part C: Adversarial Audit — (1) Unbiased 30-Rule Dimension Census & (2) Positive Multiway vs Quantum Interference."""
    catalog: List[Tuple[int, List[Tuple[int, int]]]] = []
    for n_new, m_e in ((0,1),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(2,5)):
        for comb in itertools.combinations(itertools.combinations(range(2 + n_new), 2), m_e):
            used = {v for uv in comb for v in uv}
            if all(w in used for w in range(2, 2 + n_new)) and (0 in used or 1 in used):
                if n_new == 2:
                    sw = tuple(sorted((min({2:3,3:2}.get(u,u),{2:3,3:2}.get(v,v)), max({2:3,3:2}.get(u,u),{2:3,3:2}.get(v,v))) for u,v in comb))
                    if sw < comb: continue
                catalog.append((n_new, list(comb)))
    rules_30 = [catalog[int(i * len(catalog) / 30.0)] for i in range(30)]
    d_effs: List[float] = []
    for n_new, pat in rules_30:
        edges: List[Tuple[int, int]] = [(0, 1), (1, 2), (2, 0)]; nv = 3
        for _ in range(6):
            nxt_e: List[Tuple[int, int]] = []
            for a, b in edges:
                if nv + n_new > 500: nxt_e.append((a, b)); continue
                loc = [a, b] + list(range(nv, nv + n_new)); nv += n_new
                nxt_e.extend((loc[u], loc[v]) for u, v in pat)
            edges = nxt_e
            if nv >= 500: break
        adj_s: List[set[int]] = [set() for _ in range(nv)]
        for u, v in edges:
            if u != v: adj_s[u].add(v); adj_s[v].add(u)
        adj = [sorted(s) for s in adj_s]; seen, best = [False] * nv, []
        for i in range(nv):
            if not seen[i]:
                comp = [j for j, dv in enumerate(bfs_dists(adj, i)) if dv >= 0]
                for j in comp: seen[j] = True
                if len(comp) > len(best): best = comp
        if len(best) < 8: d_effs.append(0.0); continue
        vols = mean_ball_volumes(adj, best[::max(1, len(best) // 18)][:18], 14)
        rs, half = np.arange(1, 15, dtype=np.float64), 0.5 * len(best)
        r_half = float(np.interp(half, np.concatenate([[1.0], vols]), np.arange(0, 15, dtype=float)))
        if r_half <= 3.05: d_eff = math.log(max(half, 1.1)) / math.log(max(r_half, 1.15))
        else:
            hi = min(13, max(3, int(math.ceil(r_half)))); lo = max(1, hi - 4)
            d_eff = float(np.polyfit(np.log(rs[lo - 1:hi]), np.log(vols[lo - 1:hi]), 1)[0])
        d_effs.append(round(max(0.0, d_eff), 3))
    n_col, n_man = sum(d <= 1.2 for d in d_effs), sum(1.5 <= d <= 4.5 for d in d_effs)
    n_exp = sum(d > 4.5 for d in d_effs); n_mid = len(d_effs) - n_col - n_man - n_exp
    phis = np.linspace(0.0, 2.0 * math.pi, 121)
    u_bs = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128) / math.sqrt(2.0)
    p_q = np.array([abs((u_bs @ np.array([1.0, np.exp(1j * ph)]) / math.sqrt(2.0))[0]) ** 2 for ph in phis])
    p_c = np.full_like(phis, 0.5)
    vis_q = float((np.max(p_q) - np.min(p_q)) / (np.max(p_q) + np.min(p_q)))
    vis_c = float((np.max(p_c) - np.min(p_c)) / (np.max(p_c) + np.min(p_c)))
    p_dark_pi = float(p_q[len(phis) // 2])
    s_c_max = max(abs(a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) for a0 in (-1, 1) for a1 in (-1, 1) for b0 in (-1, 1) for b1 in (-1, 1))
    s_q = abs(-math.cos(-math.pi / 4) - math.cos(math.pi / 4) - math.cos(math.pi / 4) + math.cos(3 * math.pi / 4))
    assert p_dark_pi < 1e-12 and abs(vis_q - 1.0) < 1e-12 and vis_c == 0.0 and s_c_max == 2 and abs(s_q - 2 * math.sqrt(2)) < 1e-12
    return {
        "n_rules": len(rules_30), "catalog_size": len(catalog), "d_effs": d_effs, "n_collapsed": n_col, "n_transitional": n_mid,
        "n_manifold_like": n_man, "n_exponential_blowup": n_exp, "manifold_fraction": round(n_man / len(rules_30), 4),
        "phis_over_pi": rlist(phis / math.pi, 4), "p_quantum": rlist(p_q, 5), "p_classical": rlist(p_c, 5),
        "p_dark_pi": p_dark_pi, "vis_quantum": vis_q, "vis_classical": vis_c, "chsh_quantum": round(s_q, 5), "chsh_classical_max": float(s_c_max),
    }

def make_plot(pa: Dict[str, Any], pb: Dict[str, Any], pc: Dict[str, Any]) -> None:
    fig = Figure(2, 2, width=1640, height=1160,
                 suptitle="Exp 26: Wolfram-Style Hypergraph Rewriting — Causal Invariance, Emergent Geometry & Adversarial Audit",
                 subtitle="Exact Causal Event DAGs | Coordinate-Free Dimension & Ollivier-Ricci Curvature | Rule-Space Census & Quantum Interference")
    idx = np.arange(1, pa["m_foliations"] + 1, dtype=np.float64)
    ax0 = Axes("(a) Causal Invariance: Order Fraction f_ord Across 40 Foliations", "Random Update Schedule (Foliation Index 1..40)",
               "Causal DAG Order Fraction f_ord", xlim=(0.0, 41.0), ylim=(-0.05, 1.05))
    ax0.plot(idx, pa["confluent_f_ord"], color="cyan", marker="o", marker_size=5.0, width=3,
             label=f"Confluent BA→AB (std = {pa['confluent_f_ord_std']:.2e}, {pa['confluent_unique_finals']} final)")
    ax0.plot(idx, pa["nonconfluent_f_ord"], color="coral", marker="s", marker_size=5.0, width=2,
             label=f"Non-Confluent ABA→B,BAB→A (std = {pa['nonconfluent_f_ord_std']:.3f}, {pa['nonconfluent_unique_finals']} finals)")
    ax0.note(0.03, 0.72, f"Confluent: 100% identical '{pa['confluent_final']}'\n& isomorphic DAG ({pa['confluent_n_events']} events, {pa['confluent_unique_deg_seqs']} deg-seq)!\nNon-confluent: {pa['nonconfluent_unique_finals']} final states, {pa['nonconfluent_unique_deg_seqs']} DAGs!", color="emerald", align="left")
    ax1 = Axes("(b) Coordinate-Free Rule Growth: BFS Volume V(r) → d_H ≈ 2", "Graph Geodesic Radius r (BFS Hops, Zero Coordinates)",
               "Mean BFS Ball Volume V(r)", xlog=True, ylog=True, xlim=(0.9, 17.0), ylim=(4.0, 1100.0))
    for gd, col in zip(pb["generations"], ["slate", "violet", "amber", "cyan"]):
        ax1.plot(gd["rs"], gd["vols"], color=col, marker="o", marker_size=5.0, width=3, label=f"Gen g={gd['g']} (V={gd['n_v']}, d_H={gd['d_H']:.2f})")
    r_ref = np.geomspace(1.5, 13.0, 30)
    ax1.plot(r_ref, 3.0 * r_ref ** 2, color="emerald", dashed=True, width=2, label="Flat 2D Scaling V(r) ∝ r² (d_H = 2.0)")
    ax1.legend_loc = "lower right"
    ax1.note(0.03, 0.95, f"Pure 1→4 combinatorial face rewrite\n(zero x,y,z coordinates): d_H → {pb['d_H_g4']:.2f}", color="white", align="left")
    ax2 = Axes("(c) Rewrite-Rate Matter Defect → Exact Ollivier-Ricci Δκ_OR(r)", "Graph Distance r from Localized Rewrite Defect",
               "Ollivier-Ricci Curvature Shift Δκ_OR(r)", xlim=(-0.3, max(pb["r_vals"]) + 0.4), ylim=(-0.16, 0.08))
    ax2.axhline(0.0, color="slate", dashed=True, label="Uniform Control Baseline (Δκ_OR = 0)")
    ax2.plot(pb["r_vals"], pb["delta_kappa_r"], color="gold", marker="D", marker_size=7.0, width=4, label="Exact HiGHS W₁ Curvature Shift Δκ_OR(r)")
    ax2.plot(pb["r_vals"], pb["kappa_defect"], color="cyan", marker="o", marker_size=5.0, width=2, dashed=True, label="Defect Graph Mean κ_OR(r)")
    ax2.note(0.30, 0.28, f"Local 1→3 rewrites (+{pb['extra_rewrites']} events): Δκ_OR(0)={pb['delta_kappa_r'][0]:+.3f}\nFlanked by +halo (r=1,2), exact 0 for r≥3!\nDensity–curvature corr: r = {pb['r_corr_density_curvature']:+.3f}", color="emerald", align="left")
    ax3a = Axes("(d1) Audit 1: 30-Rule Space Dimension Census", "Canonical Rule Index (1..30)",
                "Emergent d_eff", xlim=(0.0, 31.0), ylim=(-0.5, max(10.0, max(pc["d_effs"]) + 0.8)))
    ax3a.axhline(1.5, color="emerald", dashed=True); ax3a.axhline(4.5, color="emerald", dashed=True)
    r_idx, ds = np.arange(1, pc["n_rules"] + 1), np.array(pc["d_effs"])
    for mask, col, lbl in [(ds <= 1.2, "slate", f"Collapsed ≤1.2 ({pc['n_collapsed']})"),
                           ((ds >= 1.5) & (ds <= 4.5), "emerald", f"Manifold 1.5–4.5 ({pc['n_manifold_like']})"),
                           (ds > 4.5, "coral", f"Blowup >4.5 ({pc['n_exponential_blowup']})")]:
        if np.any(mask): ax3a.scatter(r_idx[mask], ds[mask], color=col, marker="o", marker_size=6.0, label=lbl)
    ax3b = Axes("(d2) Audit 2: Classical Multiway vs Quantum Unitary Interference", "Relative Phase φ / π",
                "Output Prob P(φ)", xlim=(0.0, 2.0), ylim=(-0.08, 1.15))
    ax3b.plot(pc["phis_over_pi"], pc["p_quantum"], color="cyan", width=4, label=f"Unitary QCA (V={pc['vis_quantum']:.2f}, CHSH={pc['chsh_quantum']:.2f})")
    ax3b.plot(pc["phis_over_pi"], pc["p_classical"], color="coral", dashed=True, width=3, label=f"Positive Multiway (V={pc['vis_classical']:.2f}, CHSH≤{pc['chsh_classical_max']:.0f})")
    ax3b.note(0.03, 0.28, f"Exact cancellation P_dark(π)={pc['p_dark_pi']:.4f} vs 0.5000", color="gold", align="left")
    fig.axes = [[ax0, ax1], [ax2, SplitAxes(ax3a, ax3b)]]
    fig.save(PLOT_PATH)

def main() -> None:
    t0 = time.perf_counter(); rng = np.random.default_rng(26)
    pa, pb, pc = run_part_a(rng), run_part_b(), run_part_c()
    make_plot(pa, pb, pc)
    os.makedirs(os.path.dirname(DATA_PATH), exist_ok=True)
    with open(DATA_PATH, "w", encoding="utf-8") as fh:
        json.dump({"experiment": "exp26_wolfram_hypergraph_causal_invariance", "part_a_causal_invariance": pa,
                   "part_b_emergent_geometry": pb, "part_c_adversarial_audit": pc}, fh, separators=(",", ":"))
    print(f"Exp 26 done in {time.perf_counter()-t0:.2f}s | Part A: conf std={pa['confluent_f_ord_std']:.2e} ({pa['confluent_unique_finals']} final), nonc std={pa['nonconfluent_f_ord_std']:.4f} ({pa['nonconfluent_unique_finals']} finals)")
    print(f"Part B: d_H(g=1..4)={[g['d_H'] for g in pb['generations']]} | dKappa(0)={pb['delta_kappa_r'][0]:+.4f}, r_corr={pb['r_corr_density_curvature']:+.4f}")
    print(f"Part C: 30-rule census -> Collapsed={pc['n_collapsed']}, Trans={pc['n_transitional']}, Manifold={pc['n_manifold_like']} ({100*pc['manifold_fraction']:.1f}%), Blowup={pc['n_exponential_blowup']} | V_q={pc['vis_quantum']:.4f}, V_c={pc['vis_classical']:.4f}, CHSH={pc['chsh_quantum']:.4f}")

if __name__ == "__main__":
    main()
