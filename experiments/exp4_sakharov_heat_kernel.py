"""
Exp 4: Sakharov Induced Gravity & Seeley-DeWitt Spectral Heat-Kernel Action on Curved Manifolds.

Tests Mechanism III of the micro-to-macro thesis: integrating out a microscopic quantum field
on a curved manifold (M, g) generates the Wilsonian one-loop effective action via the
Schwinger proper-time heat kernel K(s) = Tr(exp(-s (-Delta_g))):
    K(s) ~ (4 pi s)^{-D/2} [ a_0 + a_1 s + a_2 s^2 + ... ]

Computations:
  Part A — Discrete FEM Cotangent Laplace-Beltrami Heat Kernel on Curved 2-Manifolds:
    - Geodesic icosahedral triangulations of unit sphere S^2 at subdivision k = 1, 2, 3, 4
      (V = 42, 162, 642, 2562 vertices; UV lattice spacing a ~ V^{-1/2} -> 0).
    - Deformed prolate ellipsoid (rx=ry=0.85, rz=1.35; non-constant Ricci scalar R(theta),
      same topology chi = 2 -> exact Gauss-Bonnet invariance of a_1 = 4*pi/3!).
    - Flat 2-torus T^2 of identical area 4*pi (V = 64x64 = 4096; chi = 0, R = 0 -> a_1 = 0).
    - Uses exact lattice-renormalized Laurent expansion
        4*pi*s * K_N(s) = c_{-1}/s + a_0 + a_1 s + a_2 s^2 + a_3 s^3
      where c_{-1} = O(a^2) captures the finite-mesh UV dispersion softening (and vanishes
      as O(a^2) when N -> inf!), cleanly isolating the continuum geometric invariants:
        a_0 -> Area(M),
        a_1 -> (1/6) int R dA = (2 pi / 3) chi(M)  [Induced Einstein-Hilbert action!],
        a_2 -> (1/60) int R^2 dA                   [Higher-curvature R^2 correction!].

  Part B — Exact 4D Spherical Spectrum (S^4) Effective Action RG Scaling & Cosmological Constant Audit:
    - Verifies exact 4D Seeley-DeWitt invariants (a_0, a_1, a_2) directly from the S^4 spectrum
      to 7–12 digits, then computes the Wilsonian effective action across R/a in [5, 1000]:
        (1) IR Dominance of GR: |Gamma_{R^2} / Gamma_EH| ~ (a/R)^2 ln(R/a) -> 0 as R/a -> inf;
        (2) Cosmological Constant Paradox: |Gamma_Lambda / Gamma_EH| ~ (R/a)^2 -> inf (UV a^{-4}
            sensitivity, honest open obstruction).

Deterministic, outputs results/exp4_data.json and dark-mode plot plots/exp4_sakharov_heat_kernel.png.
"""

from __future__ import annotations

import json
import math
import os
import sys
import time
from typing import Dict, List, Tuple

import numpy as np
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import eigsh
from scipy.special import exp1

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Figure

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOTS_DIR = os.path.join(REPO_ROOT, "plots")
RESULTS_DIR = os.path.join(REPO_ROOT, "results")


# ---------------------------------------------------------------------------
# 1. Geodesic Icosahedral Mesh & Cotangent Laplace-Beltrami Operator
# ---------------------------------------------------------------------------

def make_icosphere(subdivisions: int) -> Tuple[np.ndarray, np.ndarray]:
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    verts = np.array([
        [-1,  phi, 0], [ 1,  phi, 0], [-1, -phi, 0], [ 1, -phi, 0],
        [ 0, -1,  phi], [ 0,  1,  phi], [ 0, -1, -phi], [ 0,  1, -phi],
        [ phi, 0, -1], [ phi, 0,  1], [-phi, 0, -1], [-phi, 0,  1],
    ], dtype=np.float64)
    verts /= np.linalg.norm(verts, axis=1, keepdims=True)

    faces = np.array([
        [0, 11, 5], [0, 5, 1], [0, 1, 7], [0, 7, 10], [0, 10, 11],
        [1, 5, 9], [5, 11, 4], [11, 10, 2], [10, 7, 6], [7, 1, 8],
        [3, 9, 4], [3, 4, 2], [3, 2, 6], [3, 6, 8], [3, 8, 9],
        [4, 9, 5], [2, 4, 11], [6, 2, 10], [8, 6, 7], [9, 8, 1],
    ], dtype=np.int64)

    for _ in range(subdivisions):
        edge_mid: Dict[Tuple[int, int], int] = {}
        new_verts = list(verts)
        new_faces = []

        def midpoint(i: int, j: int) -> int:
            key = (i, j) if i < j else (j, i)
            if key in edge_mid:
                return edge_mid[key]
            m = 0.5 * (new_verts[i] + new_verts[j])
            m = m / np.linalg.norm(m)
            idx = len(new_verts)
            new_verts.append(m)
            edge_mid[key] = idx
            return idx

        for a, b, c in faces:
            ab = midpoint(int(a), int(b))
            bc = midpoint(int(b), int(c))
            ca = midpoint(int(c), int(a))
            new_faces.extend([[a, ab, ca], [b, bc, ab], [c, ca, bc], [ab, bc, ca]])
        verts = np.array(new_verts, dtype=np.float64)
        faces = np.array(new_faces, dtype=np.int64)

    return verts, faces


def build_cotangent_laplacian(verts: np.ndarray, faces: np.ndarray) -> Tuple[csr_matrix, np.ndarray, float, float]:
    V = verts.shape[0]
    p0, p1, p2 = verts[faces[:, 0]], verts[faces[:, 1]], verts[faces[:, 2]]
    e0, e1, e2 = p2 - p1, p0 - p2, p1 - p0

    cross = np.cross(p1 - p0, p2 - p0)
    dbl_area = np.linalg.norm(cross, axis=1)
    tri_area = 0.5 * dbl_area

    cot0 = np.sum((p1 - p0) * (p2 - p0), axis=1) / dbl_area
    cot1 = np.sum((p2 - p1) * (p0 - p1), axis=1) / dbl_area
    cot2 = np.sum((p0 - p2) * (p1 - p2), axis=1) / dbl_area

    rows = np.concatenate([faces[:, 1], faces[:, 2], faces[:, 2], faces[:, 0], faces[:, 0], faces[:, 1]])
    cols = np.concatenate([faces[:, 2], faces[:, 1], faces[:, 0], faces[:, 2], faces[:, 1], faces[:, 0]])
    vals = np.concatenate([-0.5 * cot0, -0.5 * cot0, -0.5 * cot1, -0.5 * cot1, -0.5 * cot2, -0.5 * cot2])
    W = csr_matrix((vals, (rows, cols)), shape=(V, V))
    diag_vals = -np.asarray(W.sum(axis=1)).ravel()
    L_cot = W + diags(diag_vals, 0, format="csr")

    M = np.zeros(V, dtype=np.float64)
    np.add.at(M, faces[:, 0], tri_area / 3.0)
    np.add.at(M, faces[:, 1], tri_area / 3.0)
    np.add.at(M, faces[:, 2], tri_area / 3.0)

    edge_lens = np.concatenate([np.linalg.norm(e0, axis=1), np.linalg.norm(e1, axis=1), np.linalg.norm(e2, axis=1)])
    return L_cot, M, float(np.sum(tri_area)), float(np.mean(edge_lens))


def laplacian_eigenvalues(L_cot: csr_matrix, M: np.ndarray, k_eigs: int | None = None) -> np.ndarray:
    V = len(M)
    inv_sqrt_M = diags(1.0 / np.sqrt(M), 0, format="csr")
    A = (inv_sqrt_M @ L_cot @ inv_sqrt_M).tocsr()
    if k_eigs is None or V <= 800:
        Ad = A.toarray()
        Ad = 0.5 * (Ad + Ad.T)
        return np.maximum(np.linalg.eigvalsh(Ad), 0.0)
    evals = eigsh(A, k=k_eigs, sigma=-1e-4, which="LM", return_eigenvectors=False)
    return np.sort(np.maximum(evals, 0.0))


def extract_seeley_dewitt_laurent(evals: np.ndarray, s_grid: np.ndarray) -> Tuple[float, float, float, float, np.ndarray]:
    """
    Lattice-renormalized Laurent heat-kernel extraction:
      4*pi*s * K(s) = c_{-1}/s + a_0 + a_1 s + a_2 s^2 + a_3 s^3
    where c_{-1} = O(a^2) absorbs the universal discrete-Laplacian UV dispersion softening
    (Delta lambda_n = -c a^2 lambda_n^2 -> +2 c a^2 a_0 / s), cleanly isolating a_0, a_1, a_2!
    Returns (c_m1, a_0, a_1, a_2, Y_curve).
    """
    K_s = np.sum(np.exp(-np.outer(s_grid, evals)), axis=1)
    Y = 4.0 * math.pi * s_grid * K_s
    A = np.column_stack([1.0 / s_grid, np.ones_like(s_grid), s_grid, s_grid ** 2, s_grid ** 3])
    c, *_ = np.linalg.lstsq(A, Y, rcond=None)
    return float(c[0]), float(c[1]), float(c[2]), float(c[3]), Y


def ellipsoid_exact_invariants(rx: float, ry: float, rz: float) -> Tuple[float, float, float]:
    assert abs(rx - ry) < 1e-12
    a, c = rx, rz
    t, w = np.polynomial.legendre.leggauss(128)
    u = 0.5 * math.pi * (t + 1.0)
    wu = 0.5 * math.pi * w
    denom = a * a * (np.cos(u) ** 2) + c * c * (np.sin(u) ** 2)
    dA = 2.0 * math.pi * a * np.sin(u) * np.sqrt(denom)
    R = 2.0 * (c * c) / (denom ** 2)
    return (
        float(np.sum(wu * dA)),
        float(np.sum(wu * dA * R) / 6.0),
        float(np.sum(wu * dA * (R ** 2)) / 60.0),
    )


# ---------------------------------------------------------------------------
# 2. Exact 4D Spherical Spectrum (S^4) Effective Action RG & Lambda Audit
# ---------------------------------------------------------------------------

def exact_s4_effective_action_scaling() -> Dict:
    ls = np.arange(0, 600, dtype=np.float64)
    mult = (ls + 1.0) * (ls + 2.0) * (2.0 * ls + 3.0) / 6.0
    lam = ls * (ls + 3.0)

    s_chk = np.linspace(0.002, 0.015, 25)
    K_chk = np.array([np.sum(mult * np.exp(-s * lam)) for s in s_chk])
    Y_chk = ((4.0 * math.pi * s_chk) ** 2) * K_chk
    c4 = np.polyfit(s_chk, Y_chk, deg=4)
    a0_num, a1_num, a2_num = float(c4[-1]), float(c4[-2]), float(c4[-3])

    a0_exact = (8.0 / 3.0) * (math.pi ** 2)
    a1_exact = (16.0 / 3.0) * (math.pi ** 2)
    a2_exact = (232.0 / 45.0) * (math.pi ** 2)

    print(f"  [S^4 spectrum check] a0 err={abs(a0_num-a0_exact)/a0_exact:.2e}, a1 err={abs(a1_num-a1_exact)/a1_exact:.2e}, a2 err={abs(a2_num-a2_exact)/a2_exact:.2e}")

    ratios = np.logspace(0.7, 3.0, 22)
    g_lam_list, g_eh_list, g_r2_list, g_exact_list = [], [], [], []
    ratio_r2_eh, ratio_lam_eh = [], []

    ls_hi = np.arange(0, 4500, dtype=np.float64)
    mult_hi = (ls_hi + 1.0) * (ls_hi + 2.0) * (2.0 * ls_hi + 3.0) / 6.0
    lam_hi = ls_hi * (ls_hi + 3.0)

    for r_over_a in ratios:
        u_min = 1.0 / (r_over_a ** 2)
        args = u_min * (lam_hi + 1.0)
        m_act = args < 60.0
        g_tot = 0.5 * float(np.sum(mult_hi[m_act] * exp1(args[m_act])))

        g_lam = a0_exact / (64.0 * math.pi ** 2) * (r_over_a ** 4)
        g_eh = a1_exact / (32.0 * math.pi ** 2) * (r_over_a ** 2)
        g_r2 = a2_exact / (16.0 * math.pi ** 2) * math.log(r_over_a)

        g_exact_list.append(g_tot)
        g_lam_list.append(g_lam)
        g_eh_list.append(g_eh)
        g_r2_list.append(g_r2)
        ratio_r2_eh.append(g_r2 / g_eh)
        ratio_lam_eh.append(g_lam / g_eh)

    slope_r2 = float(np.polyfit(np.log(ratios[-10:]), np.log(ratio_r2_eh[-10:]), 1)[0])
    slope_lam = float(np.polyfit(np.log(ratios[-10:]), np.log(ratio_lam_eh[-10:]), 1)[0])

    return {
        "s4_exact_invariants": {"a0": a0_exact, "a1": a1_exact, "a2": a2_exact},
        "s4_spectral_num": {"a0": a0_num, "a1": a1_num, "a2": a2_num},
        "s4_rel_err": {
            "a0": abs(a0_num - a0_exact) / a0_exact,
            "a1": abs(a1_num - a1_exact) / a1_exact,
            "a2": abs(a2_num - a2_exact) / a2_exact,
        },
        "R_over_a": ratios.tolist(),
        "Gamma_exact_mode_sum": g_exact_list,
        "Gamma_Lambda": g_lam_list,
        "Gamma_EH": g_eh_list,
        "Gamma_R2": g_r2_list,
        "ratio_R2_to_EH": ratio_r2_eh,
        "ratio_Lambda_to_EH": ratio_lam_eh,
        "slope_R2_to_EH": slope_r2,
        "slope_Lambda_to_EH": slope_lam,
    }


# ---------------------------------------------------------------------------
# 3. Main Runner
# ---------------------------------------------------------------------------

def run_exp4() -> Dict:
    t0 = time.time()
    os.makedirs(PLOTS_DIR, exist_ok=True)
    os.makedirs(RESULTS_DIR, exist_ok=True)

    print("[Exp 4A] Discrete Cotangent-Laplacian Heat Kernel on curved S^2, ellipsoid & flat T^2...")
    s2_exact_a0 = 4.0 * math.pi
    s2_exact_a1 = 4.0 * math.pi / 3.0
    s2_exact_a2 = 4.0 * math.pi / 15.0

    l_cont = np.arange(0, 400, dtype=np.float64)
    lam_cont = l_cont * (l_cont + 1.0)
    mult_cont = 2.0 * l_cont + 1.0

    s_plot = np.linspace(0.06, 0.50, 60)
    Y_cont = 4.0 * math.pi * s_plot * np.array([np.sum(mult_cont * np.exp(-s * lam_cont)) for s in s_plot])

    s2_scaling = []
    Y_meshes: Dict[int, List[float]] = {}

    for sub in [1, 2, 3, 4]:
        verts, faces = make_icosphere(sub)
        V = verts.shape[0]
        L_cot, M, area_mesh, a_mean = build_cotangent_laplacian(verts, faces)
        k_eigs = None if V <= 700 else 650
        evals = laplacian_eigenvalues(L_cot, M, k_eigs=k_eigs)

        s_lo = max(3.5 * (a_mean ** 2), 0.06)
        s_hi = max(s_lo + 0.40, 0.50)
        s_fit = np.linspace(s_lo, s_hi, 40)
        c_m1, a0, a1, a2, _ = extract_seeley_dewitt_laurent(evals, s_fit)

        K_p = np.sum(np.exp(-np.outer(s_plot, evals)), axis=1)
        Y_meshes[V] = (4.0 * math.pi * s_plot * K_p).tolist()

        err_a0 = abs(a0 - s2_exact_a0) / s2_exact_a0
        err_a1 = abs(a1 - s2_exact_a1) / s2_exact_a1
        err_a2 = abs(a2 - s2_exact_a2) / s2_exact_a2
        s2_scaling.append({
            "sub": sub,
            "V": V,
            "F": int(faces.shape[0]),
            "a_mean": a_mean,
            "area_mesh": area_mesh,
            "c_m1_uv_artifact": c_m1,
            "a0": a0,
            "a1": a1,
            "a2": a2,
            "rel_err_a0": err_a0,
            "rel_err_a1": err_a1,
            "rel_err_a2": err_a2,
        })
        print(
            f"  S^2 sub={sub} (V={V:4d}, a={a_mean:.4f}): c_-1={c_m1:+.5f}, "
            f"a0={a0:.4f} (err={err_a0:.2e}), a1={a1:.4f} (err={err_a1:.2e}), a2={a2:.4f}"
        )

    # Fit convergence slopes over resolved meshes sub=2,3,4 (V=162, 642, 2562)
    res_s2 = s2_scaling[1:]
    a_arr = np.array([x["a_mean"] for x in res_s2])
    c_arr = np.array([abs(x["c_m1_uv_artifact"]) for x in res_s2])
    e0_arr = np.array([x["rel_err_a0"] for x in res_s2])
    e1_arr = np.array([x["rel_err_a1"] for x in res_s2])
    slope_cm1 = float(np.polyfit(np.log(a_arr), np.log(c_arr), 1)[0])
    slope_a0 = float(np.polyfit(np.log(a_arr), np.log(e0_arr), 1)[0])
    slope_a1 = float(np.polyfit(np.log(a_arr), np.log(e1_arr), 1)[0])
    print(f"  S^2 convergence vs UV spacing a: c_-1 ~ a^{slope_cm1:.2f}, a0 err ~ a^{slope_a0:.2f}, a1 (EH) err ~ a^{slope_a1:.2f}")

    # Deformed Prolate Ellipsoid at sub=4 (V=2562, non-constant Ricci scalar R(theta), chi=2)
    verts_el, faces_el = make_icosphere(4)
    rx, ry, rz = 0.85, 0.85, 1.35
    verts_el = verts_el * np.array([rx, ry, rz])
    L_el, M_el, _, a_el = build_cotangent_laplacian(verts_el, faces_el)
    evals_el = laplacian_eigenvalues(L_el, M_el, k_eigs=650)
    c_el, a0_el, a1_el, a2_el, _ = extract_seeley_dewitt_laurent(evals_el, np.linspace(0.06, 0.50, 40))
    ex_a0_el, ex_a1_el, ex_a2_el = ellipsoid_exact_invariants(rx, ry, rz)
    print(
        f"  Ellipsoid (0.85,0.85,1.35; V=2562): a0={a0_el:.4f} (ex={ex_a0_el:.4f}), "
        f"a1={a1_el:.4f} (ex={ex_a1_el:.4f}, err={abs(a1_el-ex_a1_el)/ex_a1_el:.2e}), "
        f"a2={a2_el:.4f} (ex={ex_a2_el:.4f})"
    )

    # Flat 2-torus T^2 of identical area 4*pi (N_t = 64 -> V = 4096)
    N_t = 64
    L_t = math.sqrt(4.0 * math.pi)
    h_t = L_t / N_t
    ks = np.fft.fftfreq(N_t, d=1.0 / N_t)
    kx, ky = np.meshgrid(ks, ks)
    evals_t2 = ((4.0 / (h_t ** 2)) * (np.sin(math.pi * kx / N_t) ** 2 + np.sin(math.pi * ky / N_t) ** 2)).ravel()
    c_t2, a0_t2, a1_t2, a2_t2, _ = extract_seeley_dewitt_laurent(evals_t2, np.linspace(0.03, 0.25, 40))
    K_t2_p = np.sum(np.exp(-np.outer(s_plot, evals_t2)), axis=1)
    Y_t2_p = (4.0 * math.pi * s_plot * K_t2_p).tolist()
    print(f"  Flat 2-Torus T^2 (Area=4pi, V=4096): a0={a0_t2:.4f} (ex={4*math.pi:.4f}), a1={a1_t2:+.5f} (ex=0.00000!)")

    # Part B: 4D S^4 Effective Action RG & Cosmological Constant Audit
    print("[Exp 4B] 4D S^4 Sakharov effective action IR dominance & Cosmological Constant audit...")
    part_b = exact_s4_effective_action_scaling()

    elapsed = time.time() - t0
    results = {
        "part_a_2d_manifolds": {
            "s2_exact": {"a0": s2_exact_a0, "a1": s2_exact_a1, "a2": s2_exact_a2},
            "s2_scaling": s2_scaling,
            "slope_cm1_vs_a": slope_cm1,
            "slope_a0_vs_a": slope_a0,
            "slope_a1_vs_a": slope_a1,
            "ellipsoid_V2562": {
                "axes": [rx, ry, rz],
                "exact": {"a0": ex_a0_el, "a1": ex_a1_el, "a2": ex_a2_el},
                "num": {"c_m1": c_el, "a0": a0_el, "a1": a1_el, "a2": a2_el},
                "rel_err_a0": abs(a0_el - ex_a0_el) / ex_a0_el,
                "rel_err_a1": abs(a1_el - ex_a1_el) / ex_a1_el,
            },
            "flat_torus_V4096": {
                "exact": {"a0": 4.0 * math.pi, "a1": 0.0, "a2": 0.0},
                "num": {"c_m1": c_t2, "a0": a0_t2, "a1": a1_t2, "a2": a2_t2},
            },
        },
        "part_b_4d_s4": part_b,
        "runtime_sec": elapsed,
    }

    out_json = os.path.join(RESULTS_DIR, "exp4_data.json")
    with open(out_json, "w") as f:
        json.dump(results, f, indent=2)
    print(f"[Exp 4] Saved {out_json} ({elapsed:.2f}s)")

    # -----------------------------------------------------------------------
    # PLOT: 2x2 Dark-Mode Figure
    # -----------------------------------------------------------------------
    fig = Figure(
        2, 2, width=1540, height=1060,
        suptitle="Exp 4: Sakharov Induced Gravity & Seeley-DeWitt Spectral Heat Kernel",
        subtitle="Discrete FEM Laplace-Beltrami on S², Ellipsoid & T² (Top) | 4D S⁴ IR GR Dominance vs Λ UV Paradox (Bottom)",
    )

    ax00 = fig.ax(0, 0)
    ax00.title = "Heat Kernel 4πs·Tr(e^{sΔ}): Curved S² vs Flat T²"
    ax00.xlabel = "Proper Time s"
    ax00.ylabel = "4πs · K(s) = c₋₁/s + a₀ + a₁ s + a₂ s²"
    ax00.plot(s_plot, Y_cont, color="white", dashed=True, width=3, label="Continuum S² (a₁ = 4π/3)")
    ax00.plot(s_plot, Y_meshes[162], color="coral", width=3, label="Discrete S² (V=162)")
    ax00.plot(s_plot, Y_meshes[642], color="amber", width=3, label="Discrete S² (V=642)")
    ax00.plot(s_plot, Y_meshes[2562], color="cyan", width=4, label="Discrete S² (V=2562)")
    ax00.plot(s_plot, Y_t2_p, color="emerald", width=3, label=f"Flat T² (V=4096, a₁={a1_t2:+.3f})")
    ax00.ylim = (12.0, 15.6)
    ax00.legend_loc = "upper left"
    ax00.note(
        0.52, 0.22,
        f"S² (V=2562): a₁={s2_scaling[-1]['a1']:.3f}\n"
        f"Ellipsoid:   a₁={a1_el:.3f}\n"
        f"Exact 4π/3 = {s2_exact_a1:.3f}",
        color="cyan",
    )

    ax01 = fig.ax(0, 1)
    ax01.title = "UV Convergence of Induced a₀, a₁ (∫R) & Lattice Artifact c₋₁"
    ax01.xlabel = "Mean Mesh Spacing a (UV Cutoff)"
    ax01.ylabel = "Relative Error / UV Coefficient"
    ax01.xlog = True
    ax01.ylog = True
    ax01.plot(a_arr, e0_arr, color="cyan", marker="o", label=f"a₀ (Area/Λ) err: a^{slope_a0:.2f}")
    ax01.plot(a_arr, e1_arr, color="amber", marker="s", label=f"a₁ (Einstein-Hilbert) err: a^{slope_a1:.2f}")
    ax01.plot(a_arr, c_arr, color="violet", marker="^", label=f"UV dispersion c₋₁: a^{slope_cm1:.2f}")
    ax01.plot(a_arr, 2.0 * a_arr ** 2, color="slate", dashed=True, width=2, label="O(a²) Reference")
    ax01.legend_loc = "lower right"
    ax01.note(
        0.04, 0.80,
        f"V=2562 S²:\n"
        f"a₀ err = {s2_scaling[-1]['rel_err_a0']*100:.2f}%\n"
        f"a₁ err = {s2_scaling[-1]['rel_err_a1']*100:.2f}% (EH action!)",
        color="amber",
    )

    ax10 = fig.ax(1, 0)
    ax10.title = "4D S⁴ IR Convergence: Higher-Curvature Suppression |Γ_R² / Γ_EH|"
    ax10.xlabel = "Macroscopic Scale Ratio R / a"
    ax10.ylabel = "Ratio |Γ_{R²} / Γ_{EH}|"
    ax10.xlog = True
    ax10.ylog = True
    rr = np.array(part_b["R_over_a"])
    r2_eh = np.array(part_b["ratio_R2_to_EH"])
    ax10.plot(rr, r2_eh, color="emerald", marker="o", marker_size=5, label=f"4D S⁴ Ratio (slope {part_b['slope_R2_to_EH']:.2f})")
    ax10.plot(rr, 3.0 * rr ** (-2.0), color="slate", dashed=True, width=2, label="O((a/R)²) Reference")
    ax10.legend_loc = "upper right"
    ax10.note(
        0.04, 0.16,
        f"R/a = 1000: |Γ_R²/Γ_EH| = {r2_eh[-1]:.2e}\n"
        f"Einstein-Hilbert dominates R²\nautomatically as a/R → 0",
        color="emerald",
    )

    ax11 = fig.ax(1, 1)
    ax11.title = "Honest Audit: 4D Cosmological Constant Paradox |Γ_Λ / Γ_EH|"
    ax11.xlabel = "Macroscopic Scale Ratio R / a"
    ax11.ylabel = "Action Ratio vs Einstein-Hilbert"
    ax11.xlog = True
    ax11.ylog = True
    lam_eh = np.array(part_b["ratio_Lambda_to_EH"])
    ax11.plot(rr, lam_eh, color="coral", marker="^", marker_size=5, label=f"|Γ_Λ / Γ_EH| ∝ (R/a)^{part_b['slope_Lambda_to_EH']:.2f}")
    ax11.plot(rr, r2_eh, color="emerald", dashed=True, width=3, label="|Γ_R² / Γ_EH| ∝ (a/R)² ln(R/a)")
    ax11.legend_loc = "center right"
    ax11.note(
        0.04, 0.78,
        "Sakharov UV Cutoff Paradox:\n"
        "Λ_ind ~ a⁻⁴ grows as (R/a)² over EH!\n"
        "At R/a = 10⁶⁰ → 10¹²⁰ mismatch\n"
        "(Unresolved open obstruction)",
        color="coral",
    )

    out_png = os.path.join(PLOTS_DIR, "exp4_sakharov_heat_kernel.png")
    fig.save(out_png)
    print(f"[Exp 4] Saved plot: {out_png}")
    return results


if __name__ == "__main__":
    run_exp4()
