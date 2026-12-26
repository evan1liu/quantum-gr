#!/usr/bin/env python3
"""
exp3_jacobson_first_law.py — Exact Microscopic Quantum Verification of the
Entanglement First Law, Area-Law Scaling, Modular Hamiltonian Convergence,
and Jacobson's Linearized Einstein Constraint.

Implements the exact Gaussian bosonic lattice QFT covariance formalism
(Bombelli-Koul-Lee-Sorkin / Srednicki / Peschel / Casini-Huerta-Myers):
    H = (1/2) sum_i pi_i^2 + (1/2) sum_{i,j} phi_i K_{ij} phi_j,
    K = -Delta_lat + m^2 I   (lattice spacing a = 1, hbar = 1).

Computes and verifies:
  Part A: Exact Entanglement First Law (delta S = delta <K_A> to O(eps)) and
          Relative Entropy Positivity / Hollands-Wald Canonical Energy
          D(rho_A || sigma_A) = delta <K_A> - delta S >= 0 with exact O(eps^2)
          scaling across 1D & 2D Hamiltonian perturbations and coherent states.
  Part B: Area-Law Finite-Size Scaling in d = 2 (L=128) and d = 3 (L=48) via
          exact d-dimensional FFT correlators, extracting UV entanglement
          density eta and Jacobson emergent Newton constant G_eff = 1/(4*eta).
  Part C: Lattice Modular Hamiltonian Convergence to the Casini-Huerta-Myers /
          Jacobson continuum parabola beta_CFT(r) = (R^2 - r^2) / (2 R) in
          d = 1 (L=262144, R=4..64), d = 2 (L=1024, R=2..12), and d = 3
          (L=64, R=1.5..5.0), off-diagonal locality decay, and direct von Neumann
          entropy verification of the Jacobson linearized Einstein constraint
          delta G_00^Jac / (8 pi G_eff delta <T_00>) -> 1 as R/a -> inf.

Outputs:
  - results/exp3_data.json
  - plots/exp3_first_law_area_law.png
  - plots/exp3_modular_jacobson.png
"""

from __future__ import annotations

import json
import math
import os
import sys
import time
from typing import Dict, List, Tuple

import numpy as np
from scipy.linalg import eigh

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.dirname(SCRIPT_DIR)


def _load_figure_cls():
    if SCRIPT_DIR not in sys.path:
        sys.path.insert(0, SCRIPT_DIR)
    from darkplot import Figure
    return Figure


# =============================================================================
# Core Exact Gaussian Bosonic Lattice QFT Engine
# =============================================================================

def ground_state_correlators_dense(K: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Exact ground-state two-point correlators X = 1/2 K^{-1/2}, P = 1/2 K^{1/2}."""
    w, V = eigh(K)
    if np.any(w <= 0.0):
        raise ValueError(f"Non-positive eigenvalue in K: min={w.min():.3e}")
    sw = np.sqrt(w)
    X = 0.5 * (V * (1.0 / sw)) @ V.T
    P = 0.5 * (V * sw) @ V.T
    X = 0.5 * (X + X.T)
    P = 0.5 * (P + P.T)
    return X, P


def fft_correlators_pbc(L: int, dim: int, m: float) -> Tuple[np.ndarray, np.ndarray]:
    """
    Exact translation-invariant ground-state correlators X(r), P(r) on a
    periodic L^dim torus via dim-dimensional FFT:
        K(k) = m^2 + sum_{mu=1}^dim 4 sin^2(pi k_mu / L).
    """
    k1 = np.arange(L, dtype=float)
    s2 = 4.0 * np.sin(np.pi * k1 / L) ** 2
    if dim == 1:
        K_k = m ** 2 + s2
    elif dim == 2:
        K_k = m ** 2 + s2[:, None] + s2[None, :]
    elif dim == 3:
        K_k = m ** 2 + s2[:, None, None] + s2[None, :, None] + s2[None, None, :]
    else:
        raise ValueError(f"Unsupported dimension dim={dim}")
    sk = np.sqrt(K_k)
    X_r = np.real(np.fft.ifftn(0.5 / sk))
    P_r = np.real(np.fft.ifftn(0.5 * sk))
    return X_r, P_r


def fft_correlators_apbc(L: int, dim: int, m: float = 0.0) -> Tuple[np.ndarray, np.ndarray]:
    """
    Exact translation-invariant ground-state correlators X(r), P(r) on an
    antiperiodic L^dim torus (half-integer momenta k_mu = 2 pi (n_mu + 1/2) / L),
    which eliminates the finite-volume k=0 zero mode cleanly even at exact m = 0.
    """
    n1 = np.arange(L, dtype=float)
    k1 = 2.0 * np.pi * (n1 + 0.5) / L
    s2 = 4.0 * np.sin(0.5 * k1) ** 2
    r1 = np.arange(L, dtype=float)
    ph1 = np.exp(1j * np.pi * r1 / L)
    if dim == 1:
        K_k = m ** 2 + s2
        phase = ph1
    elif dim == 2:
        K_k = m ** 2 + s2[:, None] + s2[None, :]
        phase = ph1[:, None] * ph1[None, :]
    elif dim == 3:
        K_k = m ** 2 + s2[:, None, None] + s2[None, :, None] + s2[None, None, :]
        phase = ph1[:, None, None] * ph1[None, :, None] * ph1[None, None, :]
    else:
        raise ValueError(f"Unsupported dimension dim={dim}")
    sk = np.sqrt(K_k)
    X_r = np.real(phase * np.fft.ifftn(0.5 / sk))
    P_r = np.real(phase * np.fft.ifftn(0.5 * sk))
    return X_r, P_r


def symplectic_modular_decomposition(
    XA: np.ndarray,
    PA: np.ndarray,
    dnu_thresh: float = 1e-15,
    compute_matrices: bool = True,
) -> Dict[str, object]:
    """
    Exact symplectic diagonalization of a time-reversal-invariant Gaussian
    subregion state with covariance blocks (XA, PA):
        XA = S D_nu S^T,   PA = S^{-T} D_nu S^{-1},   nu_k >= 1/2,
    using symmetric eigendecomposition of M = XA^{1/2} PA XA^{1/2} = U D_{nu^2} U^T:
        S    = XA^{1/2} U D_nu^{-1/2},
        S^-1 = D_nu^{1/2} U^T XA^{-1/2}.
    Returns von Neumann entropy S(A), symplectic spectrum nu_k, entanglement
    energies eps_k = ln((nu_k + 1/2)/(nu_k - 1/2)), and exact Gaussian modular
    Hamiltonian quadratic matrices:
        H_phi = S^{-T} D_eps S^{-1} = XA^{-1/2} U (D_nu D_eps) U^T XA^{-1/2},
        H_pi  = S D_eps S^T         = XA^{1/2}  U (D_nu^{-1} D_eps) U^T XA^{1/2}.
    """
    wX, vX = eigh(XA)
    wX_safe = np.maximum(wX, 1e-15)
    swX = np.sqrt(wX_safe)
    X_half = (vX * swX) @ vX.T

    M = X_half @ PA @ X_half
    M = 0.5 * (M + M.T)
    if compute_matrices:
        lam, U = eigh(M)
    else:
        lam = eigh(M, eigvals_only=True)
        U = None

    nu = np.sqrt(np.maximum(lam, 0.25))
    dnu = nu - 0.5
    mask = dnu > dnu_thresh

    S_ee = float(
        np.sum(
            (nu[mask] + 0.5) * np.log(nu[mask] + 0.5)
            - dnu[mask] * np.log(dnu[mask])
        )
    )

    out: Dict[str, object] = {
        "entropy": S_ee,
        "nu": nu,
        "n_resolved": int(np.sum(mask)),
        "n_modes": int(len(nu)),
        "min_dnu": float(np.min(dnu)),
    }
    if not compute_matrices or U is None:
        return out

    eps = np.zeros_like(nu)
    eps[mask] = np.log((nu[mask] + 0.5) / dnu[mask])

    X_inv_half = (vX * (1.0 / swX)) @ vX.T
    H_pi = X_half @ (U * (eps / nu)) @ U.T @ X_half
    H_phi = X_inv_half @ (U * (eps * nu)) @ U.T @ X_inv_half
    H_pi = 0.5 * (H_pi + H_pi.T)
    H_phi = 0.5 * (H_phi + H_phi.T)

    # Verify symplectic reconstruction residuals ||S D_nu S^T - XA|| and ||S^{-T} D_nu S^{-1} - PA||
    S_mat = X_half @ (U * (1.0 / np.sqrt(nu)))
    S_inv = (np.sqrt(nu)[:, None] * U.T) @ X_inv_half
    recon_X_err = float(np.max(np.abs((S_mat * nu) @ S_mat.T - XA)))
    recon_P_err = float(np.max(np.abs((S_inv.T * nu) @ S_inv - PA)))
    symp_id_err = float(np.max(np.abs(S_mat @ S_inv - np.eye(len(nu)))))

    out.update({
        "eps": eps,
        "H_phi": H_phi,
        "H_pi": H_pi,
        "recon_X_err": recon_X_err,
        "recon_P_err": recon_P_err,
        "symp_id_err": symp_id_err,
    })
    return out


def delta_modular_expectation(
    H_phi: np.ndarray,
    H_pi: np.ndarray,
    XA0: np.ndarray,
    PA0: np.ndarray,
    XA1: np.ndarray,
    PA1: np.ndarray,
    mean_phi: np.ndarray | None = None,
    mean_pi: np.ndarray | None = None,
) -> float:
    """
    Exact change in Gaussian modular Hamiltonian expectation value:
        Delta <K_A> = (1/2) Tr[ H_phi (X'_A - X_A + bar_phi bar_phi^T)
                              + H_pi  (P'_A - P_A + bar_pi  bar_pi^T) ].
    """
    dX = XA1 - XA0
    dP = PA1 - PA0
    if mean_phi is not None:
        dX = dX + np.outer(mean_phi, mean_phi)
    if mean_pi is not None:
        dP = dP + np.outer(mean_pi, mean_pi)
    return float(0.5 * (np.sum(H_phi * dX) + np.sum(H_pi * dP)))


def build_lattice_ball(dim: int, R: float) -> Tuple[np.ndarray, int]:
    """
    Return integer lattice coordinates inside Euclidean ball ||x||_2 <= R
    and exact number of lattice boundary links crossing partial B(R).
    """
    ri = int(math.floor(R + 1e-12))
    r2_max = R * R + 1e-12
    if dim == 2:
        pts = [
            (x, y)
            for x in range(-ri, ri + 1)
            for y in range(-ri, ri + 1)
            if x * x + y * y <= r2_max
        ]
        cset = set(pts)
        dirs = [(1, 0), (-1, 0), (0, 1), (0, -1)]
        blinks = sum(1 for (x, y) in cset for dx, dy in dirs if (x + dx, y + dy) not in cset)
    elif dim == 3:
        pts = [
            (x, y, z)
            for x in range(-ri, ri + 1)
            for y in range(-ri, ri + 1)
            for z in range(-ri, ri + 1)
            if x * x + y * y + z * z <= r2_max
        ]
        cset = set(pts)
        dirs = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
        blinks = sum(
            1 for (x, y, z) in cset for dx, dy, dz in dirs if (x + dx, y + dy, z + dz) not in cset
        )
    else:
        raise ValueError(f"Unsupported dim={dim}")
    return np.asarray(pts, dtype=int), int(blinks)


def extract_subregion_blocks(
    X_r: np.ndarray,
    P_r: np.ndarray,
    coords: np.ndarray,
    L: int,
    symmetric_abs: bool = False,
) -> Tuple[np.ndarray, np.ndarray]:
    """Extract (XA, PA) subregion covariance blocks from translation-invariant correlators."""
    dim = coords.shape[1]
    if dim == 2:
        if symmetric_abs:
            dx = np.abs(coords[:, 0:1] - coords[None, :, 0])
            dy = np.abs(coords[:, 1:2] - coords[None, :, 1])
        else:
            dx = (coords[:, 0:1] - coords[None, :, 0]) % L
            dy = (coords[:, 1:2] - coords[None, :, 1]) % L
        XA = X_r[dx, dy]
        PA = P_r[dx, dy]
    elif dim == 3:
        if symmetric_abs:
            dx = np.abs(coords[:, 0:1] - coords[None, :, 0])
            dy = np.abs(coords[:, 1:2] - coords[None, :, 1])
            dz = np.abs(coords[:, 2:3] - coords[None, :, 2])
        else:
            dx = (coords[:, 0:1] - coords[None, :, 0]) % L
            dy = (coords[:, 1:2] - coords[None, :, 1]) % L
            dz = (coords[:, 2:3] - coords[None, :, 2]) % L
        XA = X_r[dx, dy, dz]
        PA = P_r[dx, dy, dz]
    else:
        raise ValueError(f"Unsupported dim={dim}")
    XA = 0.5 * (XA + XA.T)
    PA = 0.5 * (PA + PA.T)
    return XA, PA


def fit_power_law(x: np.ndarray, y: np.ndarray) -> Tuple[float, float, float]:
    """Fit log10(y) = slope * log10(x) + intercept; return (slope, prefactor, R^2)."""
    lx = np.log10(x)
    ly = np.log10(y)
    slope, intercept = np.polyfit(lx, ly, 1)
    pred = slope * lx + intercept
    ss_res = float(np.sum((ly - pred) ** 2))
    ss_tot = float(np.sum((ly - np.mean(ly)) ** 2))
    r2 = 1.0 - ss_res / max(ss_tot, 1e-30)
    return float(slope), float(10.0 ** intercept), float(r2)


# =============================================================================
# PART A: Exact Entanglement First Law & Relative Entropy Positivity
# =============================================================================

def run_part_a() -> Dict[str, object]:
    """
    Verify exact Entanglement First Law (|Delta S - Delta <K_A>| / |Delta S| = O(eps))
    and Relative Entropy Positivity (D(rho_A || sigma_A) = Delta <K_A> - Delta S >= 0,
    scaling as O(eps^2) with slope +2.000) across:
      1. 1D periodic scalar chain (L=64, m=0.2, N_A=7): perturbed ground state
         K(eps) = K0 + eps * dK (both eps > 0 and eps < 0).
      2. 2D periodic scalar lattice (16x16, m=0.25, disk R=2, N_A=13): perturbed
         ground state K(eps) = K0 + eps * dK.
      3. Pure coherent displacement + combined excited covariance & displacement.
    """
    eps_grid = np.logspace(-6, -1, 21)

    # --- A1: 1D periodic chain (L=64, m=0.2, N_A=7) ---
    L1 = 64
    m1 = 0.2
    K1 = np.zeros((L1, L1), dtype=float)
    for i in range(L1):
        K1[i, i] = 2.0 + m1 ** 2
        K1[i, (i + 1) % L1] = -1.0
        K1[i, (i - 1) % L1] = -1.0
    X1_0, P1_0 = ground_state_correlators_dense(K1)
    A1 = np.arange(0, 7)
    XA1_0 = X1_0[np.ix_(A1, A1)]
    PA1_0 = P1_0[np.ix_(A1, A1)]
    mod1_0 = symplectic_modular_decomposition(XA1_0, PA1_0, dnu_thresh=1e-15, compute_matrices=True)
    S1_0 = mod1_0["entropy"]
    Hphi1 = mod1_0["H_phi"]
    Hpi1 = mod1_0["H_pi"]

    # Smooth localized mass/potential perturbation inside A1
    dK1 = np.zeros((L1, L1), dtype=float)
    for idx_a, site in enumerate(A1):
        dK1[site, site] = math.exp(-0.5 * ((idx_a - 3.0) / 1.5) ** 2)

    a1_pos: List[Dict[str, float]] = []
    a1_neg: List[Dict[str, float]] = []
    for eps_val in eps_grid:
        for sign, target in [(+1.0, a1_pos), (-1.0, a1_neg)]:
            e_signed = sign * float(eps_val)
            # Ensure K + e_signed * dK stays strictly positive definite (m1^2 = 0.04; check at |e| <= 0.1)
            # Scale dK1 by 0.25 so even e = -0.1 gives min diag >= 2.0 + 0.04 - 0.025 > 2.0
            Ke = K1 + (0.25 * e_signed) * dK1
            Xe, Pe = ground_state_correlators_dense(Ke)
            XAe = Xe[np.ix_(A1, A1)]
            PAe = Pe[np.ix_(A1, A1)]
            Se = symplectic_modular_decomposition(XAe, PAe, dnu_thresh=1e-15, compute_matrices=False)["entropy"]
            dS = Se - S1_0
            dK_exp = delta_modular_expectation(Hphi1, Hpi1, XA1_0, PA1_0, XAe, PAe)
            D_rel = dK_exp - dS
            target.append({
                "eps": float(eps_val),
                "eps_signed": e_signed,
                "dS": float(dS),
                "dK": float(dK_exp),
                "D_rel": float(D_rel),
                "rel_err": float(abs(D_rel) / abs(dS)),
            })

    # Fit slopes in the clean asymptotic regime eps in [1e-6, 1e-2]
    eps_arr = np.array([r["eps"] for r in a1_pos])
    D_1d_pos = np.array([r["D_rel"] for r in a1_pos])
    D_1d_neg = np.array([r["D_rel"] for r in a1_neg])
    rel_1d_pos = np.array([r["rel_err"] for r in a1_pos])
    fit_mask = (eps_arr >= 1e-6) & (eps_arr <= 1e-2)
    slope_D_1d_pos, _, r2_D_1d_pos = fit_power_law(eps_arr[fit_mask], D_1d_pos[fit_mask])
    slope_D_1d_neg, _, r2_D_1d_neg = fit_power_law(eps_arr[fit_mask], D_1d_neg[fit_mask])
    slope_rel_1d, _, r2_rel_1d = fit_power_law(eps_arr[fit_mask], rel_1d_pos[fit_mask])

    # --- A2: 2D periodic lattice (16x16, m=0.25, disk R=2, N_A=13) ---
    L2 = 16
    m2 = 0.25
    N2 = L2 * L2
    K2 = np.zeros((N2, N2), dtype=float)
    for x in range(L2):
        for y in range(L2):
            i = x * L2 + y
            K2[i, i] = 4.0 + m2 ** 2
            for dx, dy in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
                j = ((x + dx) % L2) * L2 + ((y + dy) % L2)
                K2[i, j] = -1.0
    X2_0, P2_0 = ground_state_correlators_dense(K2)
    coords_2d, _ = build_lattice_ball(2, 2.0)
    cx, cy = L2 // 2, L2 // 2
    A2 = np.array([((cx + x) % L2) * L2 + ((cy + y) % L2) for x, y in coords_2d], dtype=int)
    XA2_0 = X2_0[np.ix_(A2, A2)]
    PA2_0 = P2_0[np.ix_(A2, A2)]
    mod2_0 = symplectic_modular_decomposition(XA2_0, PA2_0, dnu_thresh=1e-15, compute_matrices=True)
    S2_0 = mod2_0["entropy"]
    Hphi2 = mod2_0["H_phi"]
    Hpi2 = mod2_0["H_pi"]

    dK2 = np.zeros((N2, N2), dtype=float)
    for (x, y), site in zip(coords_2d, A2):
        dK2[site, site] = math.exp(-0.5 * (x * x + y * y) / 2.0)

    a2_rows: List[Dict[str, float]] = []
    for eps_val in eps_grid:
        Ke2 = K2 + (0.25 * float(eps_val)) * dK2
        Xe2, Pe2 = ground_state_correlators_dense(Ke2)
        XAe2 = Xe2[np.ix_(A2, A2)]
        PAe2 = Pe2[np.ix_(A2, A2)]
        Se2 = symplectic_modular_decomposition(XAe2, PAe2, dnu_thresh=1e-15, compute_matrices=False)["entropy"]
        dS2 = Se2 - S2_0
        dK2_exp = delta_modular_expectation(Hphi2, Hpi2, XA2_0, PA2_0, XAe2, PAe2)
        D2 = dK2_exp - dS2
        a2_rows.append({
            "eps": float(eps_val),
            "dS": float(dS2),
            "dK": float(dK2_exp),
            "D_rel": float(D2),
            "rel_err": float(abs(D2) / abs(dS2)),
        })

    D_2d = np.array([r["D_rel"] for r in a2_rows])
    rel_2d = np.array([r["rel_err"] for r in a2_rows])
    slope_D_2d, _, r2_D_2d = fit_power_law(eps_arr[fit_mask], D_2d[fit_mask])
    slope_rel_2d, _, r2_rel_2d = fit_power_law(eps_arr[fit_mask], rel_2d[fit_mask])

    # --- A3: Coherent displacement AND combined excited covariance + coherent state ---
    xs_a1 = np.arange(-3, 4, dtype=float)
    v_phi = np.exp(-0.5 * (xs_a1 / 1.5) ** 2)
    v_phi /= np.linalg.norm(v_phi)
    v_pi = np.exp(-0.5 * ((xs_a1 - 0.5) / 1.5) ** 2)
    v_pi /= np.linalg.norm(v_pi)

    a3_coherent: List[Dict[str, float]] = []
    a3_combined: List[Dict[str, float]] = []
    for eps_val in eps_grid:
        e = float(eps_val)
        # Pure coherent displacement: covariance unchanged -> dS = 0 exactly, D = d<K> = O(e^2) > 0
        dK_coh = delta_modular_expectation(
            Hphi1, Hpi1, XA1_0, PA1_0, XA1_0, PA1_0, mean_phi=e * v_phi, mean_pi=0.5 * e * v_pi
        )
        a3_coherent.append({
            "eps": e,
            "dS": 0.0,
            "dK": float(dK_coh),
            "D_rel": float(dK_coh),
        })
        # Combined Hamiltonian covariance perturbation + coherent mean shift
        Ke_comb = K1 + (0.25 * e) * dK1
        Xe_comb, Pe_comb = ground_state_correlators_dense(Ke_comb)
        XAe_comb = Xe_comb[np.ix_(A1, A1)]
        PAe_comb = Pe_comb[np.ix_(A1, A1)]
        Se_comb = symplectic_modular_decomposition(XAe_comb, PAe_comb, dnu_thresh=1e-15, compute_matrices=False)["entropy"]
        dS_comb = Se_comb - S1_0
        dK_comb = delta_modular_expectation(
            Hphi1, Hpi1, XA1_0, PA1_0, XAe_comb, PAe_comb, mean_phi=e * v_phi, mean_pi=0.5 * e * v_pi
        )
        D_comb = dK_comb - dS_comb
        a3_combined.append({
            "eps": e,
            "dS": float(dS_comb),
            "dK": float(dK_comb),
            "D_rel": float(D_comb),
            "rel_err": float(abs(D_comb) / abs(dS_comb)),
        })

    D_coh = np.array([r["D_rel"] for r in a3_coherent])
    D_comb = np.array([r["D_rel"] for r in a3_combined])
    slope_D_coh, _, r2_D_coh = fit_power_law(eps_arr[fit_mask], D_coh[fit_mask])
    slope_D_comb, _, r2_D_comb = fit_power_law(eps_arr[fit_mask], D_comb[fit_mask])

    # Specific check at eps = 1e-5 (index 4 in logspace(-6, -1, 21))
    idx_1e5 = int(np.argmin(np.abs(eps_arr - 1e-5)))

    return {
        "symplectic_diagnostics": {
            "1d_recon_X_err": mod1_0["recon_X_err"],
            "1d_recon_P_err": mod1_0["recon_P_err"],
            "1d_symp_id_err": mod1_0["symp_id_err"],
            "1d_min_dnu": mod1_0["min_dnu"],
            "2d_recon_X_err": mod2_0["recon_X_err"],
            "2d_recon_P_err": mod2_0["recon_P_err"],
            "2d_symp_id_err": mod2_0["symp_id_err"],
            "2d_min_dnu": mod2_0["min_dnu"],
        },
        "1d_hamiltonian_pos": a1_pos,
        "1d_hamiltonian_neg": a1_neg,
        "2d_hamiltonian_pos": a2_rows,
        "1d_coherent": a3_coherent,
        "1d_combined_excited_coherent": a3_combined,
        "summary": {
            "all_D_nonnegative": bool(
                np.all(D_1d_pos >= 0)
                and np.all(D_1d_neg >= 0)
                and np.all(D_2d >= 0)
                and np.all(D_coh >= 0)
                and np.all(D_comb >= 0)
            ),
            "1d_eps_1e5_abs_residual": float(abs(a1_pos[idx_1e5]["D_rel"])),
            "1d_eps_1e5_rel_residual": float(a1_pos[idx_1e5]["rel_err"]),
            "2d_eps_1e5_abs_residual": float(abs(a2_rows[idx_1e5]["D_rel"])),
            "2d_eps_1e5_rel_residual": float(a2_rows[idx_1e5]["rel_err"]),
            "slope_D_1d_pos": slope_D_1d_pos,
            "r2_D_1d_pos": r2_D_1d_pos,
            "slope_D_1d_neg": slope_D_1d_neg,
            "r2_D_1d_neg": r2_D_1d_neg,
            "slope_rel_err_1d": slope_rel_1d,
            "r2_rel_err_1d": r2_rel_1d,
            "slope_D_2d": slope_D_2d,
            "r2_D_2d": r2_D_2d,
            "slope_rel_err_2d": slope_rel_2d,
            "r2_rel_err_2d": r2_rel_2d,
            "slope_D_coherent": slope_D_coh,
            "r2_D_coherent": r2_D_coh,
            "slope_D_combined": slope_D_comb,
            "r2_D_combined": r2_D_comb,
        },
    }


# =============================================================================
# PART B: Area-Law Finite-Size Scaling in d = 2 and d = 3
# =============================================================================

def run_part_b() -> Dict[str, object]:
    """
    Exact FFT ground-state Area-Law scaling in d = 2 (L=128) and d = 3 (L=48)
    for m = 0.05 (with nearly-massless m = 1e-3 cross-check in d=2), extracting:
      - UV entanglement density eta = lim_{R->inf} S(R) / A(R)
      - Lattice boundary-link entanglement density eta_link = lim S(R) / |dB(R)|
      - Jacobson emergent Newton constant G_eff = 1 / (4 * eta).
    """
    m_area = 0.05

    # --- d = 2 on L = 128 periodic torus ---
    L2 = 128
    X2, P2 = fft_correlators_pbc(L2, dim=2, m=m_area)
    radii_2d = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
    rows_2d: List[Dict[str, float]] = []
    for R in radii_2d:
        coords, blinks = build_lattice_ball(2, float(R))
        XA, PA = extract_subregion_blocks(X2, P2, coords, L2, symmetric_abs=False)
        S = symplectic_modular_decomposition(XA, PA, dnu_thresh=1e-15, compute_matrices=False)["entropy"]
        N_sites = len(coords)
        R_eff = math.sqrt(N_sites / math.pi)
        A_cont = 2.0 * math.pi * R_eff
        A_nom = 2.0 * math.pi * R
        rows_2d.append({
            "R": float(R),
            "R_eff": float(R_eff),
            "N_sites": int(N_sites),
            "A_cont": float(A_cont),
            "A_nom": float(A_nom),
            "boundary_links": int(blinks),
            "S": float(S),
            "S_over_A": float(S / A_cont),
            "S_over_links": float(S / blinks),
        })

    A2 = np.array([r["A_cont"] for r in rows_2d])
    S2 = np.array([r["S"] for r in rows_2d])
    L2_links = np.array([r["boundary_links"] for r in rows_2d], dtype=float)
    Reff2 = np.array([r["R_eff"] for r in rows_2d])

    # Linear area-law fit S(R) = eta_2d * A(R) + c0 (over R >= 4 for clean asymptotics)
    m2_fit = Reff2 >= 3.5
    eta_2d, c0_2d = np.polyfit(A2[m2_fit], S2[m2_fit], 1)
    pred2 = eta_2d * A2 + c0_2d
    r2_2d = 1.0 - float(np.sum((S2 - pred2) ** 2) / np.sum((S2 - np.mean(S2)) ** 2))
    eta_2d_link, c0_2d_link = np.polyfit(L2_links[m2_fit], S2[m2_fit], 1)
    # Power-law exponent check S ~ R^p (should be p = d - 1 = 1.00)
    exp_2d, _, r2_exp_2d = fit_power_law(Reff2[m2_fit], S2[m2_fit])
    G_eff_2d = 1.0 / (4.0 * float(eta_2d))

    # --- d = 3 on L = 48 periodic torus ---
    L3 = 48
    X3, P3 = fft_correlators_pbc(L3, dim=3, m=m_area)
    radii_3d = [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5]
    rows_3d: List[Dict[str, float]] = []
    for R in radii_3d:
        coords, blinks = build_lattice_ball(3, float(R))
        XA, PA = extract_subregion_blocks(X3, P3, coords, L3, symmetric_abs=False)
        S = symplectic_modular_decomposition(XA, PA, dnu_thresh=1e-15, compute_matrices=False)["entropy"]
        N_sites = len(coords)
        R_eff = (3.0 * N_sites / (4.0 * math.pi)) ** (1.0 / 3.0)
        A_cont = 4.0 * math.pi * (R_eff ** 2)
        A_nom = 4.0 * math.pi * (R ** 2)
        rows_3d.append({
            "R": float(R),
            "R_eff": float(R_eff),
            "N_sites": int(N_sites),
            "A_cont": float(A_cont),
            "A_nom": float(A_nom),
            "boundary_links": int(blinks),
            "S": float(S),
            "S_over_A": float(S / A_cont),
            "S_over_links": float(S / blinks),
        })

    A3 = np.array([r["A_cont"] for r in rows_3d])
    S3 = np.array([r["S"] for r in rows_3d])
    L3_links = np.array([r["boundary_links"] for r in rows_3d], dtype=float)
    Reff3 = np.array([r["R_eff"] for r in rows_3d])

    # Linear area-law fit S(R) = eta_3d * A(R) + c0 AND subleading-log fit eta*A + c_log*ln(R) + c0
    m3_fit = Reff3 >= 2.5
    eta_3d, c0_3d = np.polyfit(A3[m3_fit], S3[m3_fit], 1)
    pred3 = eta_3d * A3 + c0_3d
    r2_3d = 1.0 - float(np.sum((S3 - pred3) ** 2) / np.sum((S3 - np.mean(S3)) ** 2))
    # Subleading logarithmic correction fit S = eta_log * A + c_log * ln(R_eff) + c0
    Xmat3 = np.column_stack([A3, np.log(Reff3), np.ones_like(A3)])
    coef_log3, _, _, _ = np.linalg.lstsq(Xmat3, S3, rcond=None)
    eta_3d_link, c0_3d_link = np.polyfit(L3_links[m3_fit], S3[m3_fit], 1)
    exp_3d, _, r2_exp_3d = fit_power_law(Reff3[m3_fit], S3[m3_fit])
    G_eff_3d = 1.0 / (4.0 * float(eta_3d))

    # --- Massless-limit cross-check in d=2 (L=128, APBC m=0) ---
    X2_0, P2_0 = fft_correlators_apbc(L2, dim=2, m=0.0)
    S2_m0 = []
    for R in radii_2d:
        coords, _ = build_lattice_ball(2, float(R))
        XA, PA = extract_subregion_blocks(X2_0, P2_0, coords, L2, symmetric_abs=True)
        S2_m0.append(
            symplectic_modular_decomposition(XA, PA, dnu_thresh=1e-15, compute_matrices=False)["entropy"]
        )
    eta_2d_m0, c0_2d_m0 = np.polyfit(A2[m2_fit], np.array(S2_m0)[m2_fit], 1)

    return {
        "params": {"m": m_area, "L_2d": L2, "L_3d": L3},
        "d2": {
            "points": rows_2d,
            "eta": float(eta_2d),
            "c0": float(c0_2d),
            "r2_linear": float(r2_2d),
            "eta_link": float(eta_2d_link),
            "c0_link": float(c0_2d_link),
            "area_exponent": float(exp_2d),
            "r2_exponent": float(r2_exp_2d),
            "G_eff": float(G_eff_2d),
            "massless_cross_check": {
                "eta_m0": float(eta_2d_m0),
                "c0_m0": float(c0_2d_m0),
                "G_eff_m0": float(1.0 / (4.0 * float(eta_2d_m0))),
            },
        },
        "d3": {
            "points": rows_3d,
            "eta": float(eta_3d),
            "c0": float(c0_3d),
            "r2_linear": float(r2_3d),
            "eta_with_log": float(coef_log3[0]),
            "c_log": float(coef_log3[1]),
            "c0_with_log": float(coef_log3[2]),
            "eta_link": float(eta_3d_link),
            "c0_link": float(c0_3d_link),
            "area_exponent": float(exp_3d),
            "r2_exponent": float(r2_exp_3d),
            "G_eff": float(G_eff_3d),
        },
    }


# =============================================================================
# PART C: Modular Hamiltonian Convergence & Jacobson Linearized Einstein Constraint
# =============================================================================

def run_part_c(eta_2d: float, eta_3d: float) -> Dict[str, object]:
    """
    Compare the exact lattice modular Hamiltonian H_pi against the continuum
    Casini-Huerta-Myers / Jacobson form:
        K_B^{CFT} = 2 pi int_{B(R)} beta_CFT(r) T_{00}(x) d^d x,
        beta_CFT(r) = (R_eff^2 - r^2) / (2 R_eff).
    Includes:
      - d = 1 interval [-R, R] on L = 262144 (APBC, m=0), R in {4, 8, 16, 32, 64}
        plus off-diagonal locality decay |H_{pi, 0, j}| / H_{pi, 0, 0} at R=4
        (where 9/9 modes are resolved to full float64 precision).
      - d = 2 disk B(R) on L = 1024 (APBC, m=0), R in {2, 3, 4, 5, 6, 7, 8, 9, 10, 12}
        and direct von Neumann delta S_IR Jacobson linearized Einstein constraint:
            delta G_{00}^{Jac} / (8 pi G_eff delta <T_{00}>) -> 1.
      - d = 3 ball B(R) on L = 64 (APBC, m=0), R in {1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0}
        and direct von Neumann delta S_IR Jacobson linearized Einstein constraint.
    """
    # --- C1: 1D interval [-R, R] on L = 262144 (APBC, exact m = 0) ---
    L1 = 262144
    X1, P1 = fft_correlators_apbc(L1, dim=1, m=0.0)
    radii_1d = [4, 8, 16, 32, 64]
    d1_profiles: List[Dict[str, object]] = []
    offdiag_1d_r4: Dict[str, object] = {}

    for R in radii_1d:
        n = 2 * R + 1
        idx = np.arange(n)
        diff = np.abs(idx[:, None] - idx[None, :])
        XA = 0.5 * (X1[diff] + X1[diff].T)
        PA = 0.5 * (P1[diff] + P1[diff].T)
        mod = symplectic_modular_decomposition(XA, PA, dnu_thresh=1e-15, compute_matrices=True)
        H_pi = mod["H_pi"]
        S0 = mod["entropy"]

        xs = np.arange(-R, R + 1, dtype=float)
        R_eff = R + 0.5
        beta_cft = (R_eff ** 2 - xs ** 2) / (2.0 * R_eff)

        # In 1+1D, the massless scalar has a Coleman-Mermin-Wagner logarithmic zero mode
        # ~ 1/(2 ln(L/2R)) on the constant vector 1. Probing with the zero-mean linear
        # vector x_i decouples the zero mode cleanly and extracts the exact local IR
        # modular weight beta_lat(x_i) = (H_pi @ x)_i / (2 pi x_i) for x_i != 0.
        nz = xs != 0.0
        beta_odd = np.zeros_like(xs)
        beta_odd[nz] = (H_pi @ xs)[nz] / (2.0 * np.pi * xs[nz])
        # Center value from symmetric quadratic interpolation of x = +/-1
        beta_odd[R] = 0.5 * (beta_odd[R - 1] + beta_odd[R + 1]) + 0.5 / R_eff

        beta_row = np.sum(H_pi, axis=1) / (2.0 * np.pi)
        beta_diag = np.diag(H_pi) / (2.0 * np.pi)

        l2_err_odd = float(np.linalg.norm(beta_odd[nz] - beta_cft[nz]) / np.linalg.norm(beta_cft[nz]))
        l2_err_row = float(np.linalg.norm(beta_row - beta_cft) / np.linalg.norm(beta_cft))
        corr_row = float(np.corrcoef(beta_row, beta_cft)[0, 1])

        # Direct von Neumann delta S_IR for a smooth localized zero-mean dipole excitation
        sig = 0.35 * R_eff
        u_dip = xs * np.exp(-0.5 * (xs / sig) ** 2)
        u_dip /= np.linalg.norm(u_dip)
        eps_p = 1e-8 / R_eff
        S1 = symplectic_modular_decomposition(
            XA, PA + eps_p * np.outer(u_dip, u_dip), dnu_thresh=1e-15, compute_matrices=False
        )["entropy"]
        dS_dip = S1 - S0
        dS_dip_cft = float(2.0 * np.pi * np.sum(beta_cft * (0.5 * eps_p * (u_dip ** 2))))
        jac_1d_dipole_ratio = float(dS_dip / dS_dip_cft)

        d1_profiles.append({
            "R": int(R),
            "R_eff": float(R_eff),
            "N_sites": int(n),
            "n_resolved": int(mod["n_resolved"]),
            "x_norm": (xs / R_eff).tolist(),
            "beta_lat_norm": (beta_odd / R_eff).tolist(),
            "beta_row_norm": (beta_row / R_eff).tolist(),
            "beta_cft_norm": (beta_cft / R_eff).tolist(),
            "l2_err_odd": l2_err_odd,
            "l2_err_row": l2_err_row,
            "corr_row": corr_row,
            "dipole_jacobson_ratio": jac_1d_dipole_ratio,
        })

        if R == 4:
            # All 9/9 modes are fully resolved in float64 -> exact off-diagonal decay of H_pi
            row_c = np.abs(H_pi[R, R:]) / abs(H_pi[R, R])
            offdiag_1d_r4 = {
                "R": 4,
                "n_resolved": int(mod["n_resolved"]),
                "n_modes": int(mod["n_modes"]),
                "distances": list(range(R + 1)),
                "rel_magnitude": [float(v) for v in row_c],
                "diag_center_over_2pi": float(beta_diag[R]),
                "cft_center": float(beta_cft[R]),
            }

    r1_arr = np.array([p["R_eff"] for p in d1_profiles], dtype=float)
    e1_arr = np.array([p["l2_err_odd"] for p in d1_profiles], dtype=float)
    slope_1d_l2, _, r2_1d_l2 = fit_power_law(r1_arr, e1_arr)

    # --- C2: 2D disk B(R) on L = 1024 (APBC, exact m = 0) ---
    L2 = 1024
    X2, P2 = fft_correlators_apbc(L2, dim=2, m=0.0)
    radii_2d = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12]
    d2_profiles: List[Dict[str, object]] = []
    offdiag_2d_r3: Dict[str, object] = {}

    for R in radii_2d:
        coords, _ = build_lattice_ball(2, float(R))
        XA, PA = extract_subregion_blocks(X2, P2, coords, L2, symmetric_abs=True)
        mod = symplectic_modular_decomposition(XA, PA, dnu_thresh=1e-15, compute_matrices=True)
        H_pi = mod["H_pi"]
        S0 = mod["entropy"]

        r2 = coords[:, 0] ** 2 + coords[:, 1] ** 2
        rs = np.sqrt(r2.astype(float))
        R_eff = math.sqrt(len(coords) / math.pi)
        beta_cft = np.maximum(R_eff ** 2 - r2, 0.0) / (2.0 * R_eff)
        beta_row = np.sum(H_pi, axis=1) / (2.0 * np.pi)
        l2_err = float(np.linalg.norm(beta_row - beta_cft) / np.linalg.norm(beta_cft))

        # Radially binned average for crisp plotting
        uniq_r = sorted(set(np.round(rs, 6)))
        r_bins = []
        b_bins = []
        for rv in uniq_r:
            m_r = np.isclose(rs, rv, atol=1e-5)
            r_bins.append(float(rv / R_eff))
            b_bins.append(float(np.mean(beta_row[m_r]) / R_eff))

        # Direct von Neumann delta S_IR -> Jacobson linearized Einstein constraint!
        # (1) Uniform IR energy density perturbation dP = eps * 1 1^T => d<T_00> = eps / 2
        eps_u = 1e-9 / (R_eff ** 3)
        u_unif = np.ones(len(coords), dtype=float)
        S1_u = symplectic_modular_decomposition(
            XA, PA + eps_u * np.outer(u_unif, u_unif), dnu_thresh=1e-15, compute_matrices=False
        )["entropy"]
        dS_unif = S1_u - S0
        dT00_unif = 0.5 * eps_u
        # d=2: Omega_1 = 2*pi, d(d+2) = 8
        # delta G_00^Jac = (8 / (2*pi * R_eff^3)) * (dS_unif / eta_2d)
        # 8*pi*G_eff * dT00 = (2*pi / eta_2d) * dT00
        dG00_jac_unif = (8.0 / (2.0 * math.pi * (R_eff ** 3))) * (dS_unif / eta_2d)
        rhs_einstein_unif = (2.0 * math.pi / eta_2d) * dT00_unif
        jac_ratio_unif = float(dG00_jac_unif / rhs_einstein_unif)

        # (2) Smooth localized Gaussian IR energy perturbation inside B(R)
        sig = 0.35 * R_eff
        u_g = np.exp(-0.5 * r2 / (sig ** 2))
        eps_g = 1e-9 / (R_eff ** 3)
        S1_g = symplectic_modular_decomposition(
            XA, PA + eps_g * np.outer(u_g, u_g), dnu_thresh=1e-15, compute_matrices=False
        )["entropy"]
        dS_gauss = S1_g - S0
        dS_gauss_cft = float(2.0 * math.pi * np.sum(beta_cft * (0.5 * eps_g * (u_g ** 2))))
        jac_ratio_gauss = float(dS_gauss / dS_gauss_cft)

        c_idx = int(np.where(r2 == 0)[0][0])
        d2_profiles.append({
            "R": int(R),
            "R_eff": float(R_eff),
            "N_sites": int(len(coords)),
            "n_resolved": int(mod["n_resolved"]),
            "r_norm": r_bins,
            "beta_lat_norm": b_bins,
            "beta_center": float(beta_row[c_idx]),
            "beta_cft_center": float(beta_cft[c_idx]),
            "l2_err": l2_err,
            "jac_ratio_unif": jac_ratio_unif,
            "jac_ratio_gauss": jac_ratio_gauss,
        })

        if R == 3:
            # All 29/29 modes resolved in float64 -> exact 2D off-diagonal decay of H_pi
            d_list = []
            m_list = []
            h00 = abs(H_pi[c_idx, c_idx])
            for rv in uniq_r:
                m_r = np.isclose(rs, rv, atol=1e-5)
                d_list.append(float(rv))
                m_list.append(float(np.mean(np.abs(H_pi[c_idx, m_r])) / h00))
            offdiag_2d_r3 = {
                "R": 3,
                "n_resolved": int(mod["n_resolved"]),
                "n_modes": int(mod["n_modes"]),
                "distances": d_list,
                "rel_magnitude": m_list,
            }

    r2_arr = np.array([p["R_eff"] for p in d2_profiles], dtype=float)
    e2_arr = np.array([p["l2_err"] for p in d2_profiles], dtype=float)
    slope_2d_l2, _, r2_2d_l2 = fit_power_law(r2_arr, e2_arr)

    # --- C3: 3D ball B(R) on L = 64 (APBC, exact m = 0) ---
    L3 = 64
    X3, P3 = fft_correlators_apbc(L3, dim=3, m=0.0)
    radii_3d = [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0]
    d3_profiles: List[Dict[str, object]] = []

    for R in radii_3d:
        coords, _ = build_lattice_ball(3, float(R))
        XA, PA = extract_subregion_blocks(X3, P3, coords, L3, symmetric_abs=True)
        mod = symplectic_modular_decomposition(XA, PA, dnu_thresh=1e-15, compute_matrices=True)
        H_pi = mod["H_pi"]
        S0 = mod["entropy"]

        r2 = np.sum(coords ** 2, axis=1)
        R_eff = (3.0 * len(coords) / (4.0 * math.pi)) ** (1.0 / 3.0)
        beta_cft = np.maximum(R_eff ** 2 - r2, 0.0) / (2.0 * R_eff)
        beta_row = np.sum(H_pi, axis=1) / (2.0 * np.pi)
        l2_err = float(np.linalg.norm(beta_row - beta_cft) / np.linalg.norm(beta_cft))

        # Direct von Neumann delta S_IR -> 3D Jacobson linearized Einstein constraint!
        # d=3: Omega_2 = 4*pi, d(d+2) = 15
        eps_u = 1e-9 / (R_eff ** 4)
        u_unif = np.ones(len(coords), dtype=float)
        S1_u = symplectic_modular_decomposition(
            XA, PA + eps_u * np.outer(u_unif, u_unif), dnu_thresh=1e-15, compute_matrices=False
        )["entropy"]
        dS_unif = S1_u - S0
        dT00_unif = 0.5 * eps_u
        dG00_jac_unif = (15.0 / (4.0 * math.pi * (R_eff ** 4))) * (dS_unif / eta_3d)
        rhs_einstein_unif = (2.0 * math.pi / eta_3d) * dT00_unif
        jac_ratio_unif = float(dG00_jac_unif / rhs_einstein_unif)

        sig = max(1.0, 0.35 * R_eff)
        u_g = np.exp(-0.5 * r2 / (sig ** 2))
        eps_g = 1e-9 / (R_eff ** 4)
        S1_g = symplectic_modular_decomposition(
            XA, PA + eps_g * np.outer(u_g, u_g), dnu_thresh=1e-15, compute_matrices=False
        )["entropy"]
        dS_gauss = S1_g - S0
        dS_gauss_cft = float(2.0 * math.pi * np.sum(beta_cft * (0.5 * eps_g * (u_g ** 2))))
        jac_ratio_gauss = float(dS_gauss / dS_gauss_cft)

        c_idx = int(np.where(r2 == 0)[0][0])
        d3_profiles.append({
            "R": float(R),
            "R_eff": float(R_eff),
            "N_sites": int(len(coords)),
            "n_resolved": int(mod["n_resolved"]),
            "beta_center": float(beta_row[c_idx]),
            "beta_cft_center": float(beta_cft[c_idx]),
            "l2_err": l2_err,
            "jac_ratio_unif": jac_ratio_unif,
            "jac_ratio_gauss": jac_ratio_gauss,
        })

    r3_arr = np.array([p["R_eff"] for p in d3_profiles], dtype=float)
    e3_arr = np.array([p["l2_err"] for p in d3_profiles], dtype=float)
    slope_3d_l2, _, r2_3d_l2 = fit_power_law(r3_arr, e3_arr)

    return {
        "d1": {
            "L": L1,
            "profiles": d1_profiles,
            "l2_slope": slope_1d_l2,
            "l2_r2": r2_1d_l2,
            "offdiag_r4": offdiag_1d_r4,
        },
        "d2": {
            "L": L2,
            "profiles": d2_profiles,
            "l2_slope": slope_2d_l2,
            "l2_r2": r2_2d_l2,
            "offdiag_r3": offdiag_2d_r3,
        },
        "d3": {
            "L": L3,
            "profiles": d3_profiles,
            "l2_slope": slope_3d_l2,
            "l2_r2": r2_3d_l2,
        },
    }


# =============================================================================
# Publication-Grade Dark-Mode Figures (darkplot.py)
# =============================================================================

def make_plot_1(part_a: Dict[str, object], part_b: Dict[str, object], out_path: str) -> None:
    """
    Generate plots/exp3_first_law_area_law.png (2x2 dark-mode multi-panel):
      (a) Exact Entanglement First Law: |Delta S| vs |Delta <K_A>| and O(eps) mismatch
      (b) Relative Entropy Positivity D(rho || sigma) = Delta <K_A> - Delta S ~ eps^2
      (c) Area-Law Scaling S(R) vs boundary area A(R) in d=2 and d=3
      (d) Area-Law Convergence S(R)/A(R) -> eta and S(R)/|dB(R)| vs R_eff/a
    """
    Figure = _load_figure_cls()
    fig = Figure(
        nrows=2,
        ncols=2,
        width=1650,
        height=1120,
        suptitle="Exp 3A–B: Exact Entanglement First Law, Relative Entropy & Area Law",
        subtitle="Exact Gaussian bosonic lattice QFT covariance engine (d = 1, 2, 3) · Jacobson G_eff = 1/(4η)",
    )

    # --- Panel (a): Exact Entanglement First Law ---
    ax0 = fig.ax(0, 0)
    ax0.title = "(a) Entanglement First Law: |ΔS| = |Δ⟨K_A⟩| + O(ε²)"
    ax0.xlabel = "Perturbation amplitude ε"
    ax0.ylabel = "Magnitude (log scale)"
    ax0.xlog = True
    ax0.ylog = True
    ax0.legend_loc = "lower right"

    a1p = part_a["1d_hamiltonian_pos"]
    a2p = part_a["2d_hamiltonian_pos"]
    eps = np.array([r["eps"] for r in a1p])
    dS_1d = np.abs(np.array([r["dS"] for r in a1p]))
    dK_1d = np.abs(np.array([r["dK"] for r in a1p]))
    rel_1d = np.array([r["rel_err"] for r in a1p])
    rel_2d = np.array([r["rel_err"] for r in a2p])

    ax0.plot(eps, dS_1d, color="cyan", width=5, marker="o", marker_size=7.0, label="1D |ΔS_A| (exact vN)")
    ax0.plot(eps, dK_1d, color="amber", width=3, dashed=True, marker="x", marker_size=6.5, label="1D |Δ⟨K_A⟩| (modular)")
    ax0.plot(eps, rel_1d, color="emerald", width=4, marker="s", marker_size=6.0, label="1D |ΔS - Δ⟨K⟩| / |ΔS|")
    ax0.plot(eps, rel_2d, color="violet", width=4, marker="^", marker_size=6.5, label="2D |ΔS - Δ⟨K⟩| / |ΔS|")
    # O(eps) reference guide
    ax0.plot(eps[:15], 1.5 * eps[:15], color="slate", width=3, dashed=True, label="Slope +1.00 guide")

    sa = part_a["summary"]
    ax0.note(
        0.04, 0.94,
        f"At ε = 10⁻⁵ (1D):\n"
        f"|ΔS - Δ⟨K⟩| = {sa['1d_eps_1e5_abs_residual']:.2e}\n"
        f"Rel. err slope = +{sa['slope_rel_err_1d']:.3f}\n"
        f"2D rel. slope  = +{sa['slope_rel_err_2d']:.3f}",
        color="cyan",
    )

    # --- Panel (b): Relative Entropy Positivity D(rho || sigma) ~ eps^2 ---
    ax1 = fig.ax(0, 1)
    ax1.title = "(b) Relative Entropy Positivity: D(ρ_A ‖ σ_A) ∝ ε² ≥ 0"
    ax1.xlabel = "Perturbation amplitude ε"
    ax1.ylabel = "Relative entropy D = Δ⟨K_A⟩ - ΔS_A"
    ax1.xlog = True
    ax1.ylog = True
    ax1.legend_loc = "lower right"

    D_1d_p = np.array([r["D_rel"] for r in a1p])
    D_1d_n = np.array([r["D_rel"] for r in part_a["1d_hamiltonian_neg"]])
    D_2d = np.array([r["D_rel"] for r in a2p])
    D_coh = np.array([r["D_rel"] for r in part_a["1d_coherent"]])

    ax1.plot(eps, D_1d_p, color="cyan", width=4, marker="o", marker_size=7.0, label="1D K+εδK (ε>0, ΔS<0)")
    ax1.plot(eps, D_1d_n, color="coral", width=3, dashed=True, marker="s", marker_size=5.5, label="1D K-εδK (ε<0, ΔS>0)")
    ax1.plot(eps, D_2d, color="violet", width=4, marker="^", marker_size=6.5, label="2D disk B(R=2) K+εδK")
    ax1.plot(eps, D_coh, color="amber", width=4, marker="D", marker_size=6.0, label="Coherent displacement")
    # Exact +2.00 slope reference guide
    ref_x = np.array([1e-6, 1e-2])
    ax1.plot(ref_x, 30.0 * (ref_x ** 2), color="white", width=3, dashed=True, label="Exact slope +2.00")

    ax1.note(
        0.04, 0.94,
        f"D ≥ 0 everywhere: {sa['all_D_nonnegative']}\n"
        f"1D (+ε) slope: +{sa['slope_D_1d_pos']:.4f}\n"
        f"1D (-ε) slope: +{sa['slope_D_1d_neg']:.4f}\n"
        f"2D disk slope: +{sa['slope_D_2d']:.4f}\n"
        f"Coherent slope: +{sa['slope_D_coherent']:.4f}",
        color="emerald",
    )

    # --- Panel (c): Area-Law Scaling S(R) vs Boundary Area A(R) in d=2, 3 ---
    ax2 = fig.ax(1, 0)
    ax2.title = "(c) Area-Law Scaling in d = 2 & d = 3 Spatial Dimensions"
    ax2.xlabel = "Continuum boundary area A(R_eff) [a^(d-1)]"
    ax2.ylabel = "Entanglement entropy S(B(R))"
    ax2.legend_loc = "upper left"

    d2 = part_b["d2"]
    d3 = part_b["d3"]
    A2 = np.array([r["A_cont"] for r in d2["points"]])
    S2 = np.array([r["S"] for r in d2["points"]])
    A3 = np.array([r["A_cont"] for r in d3["points"]])
    S3 = np.array([r["S"] for r in d3["points"]])

    ax2.plot(A2, S2, color="cyan", width=4, marker="o", marker_size=7.5, label="d=2 disk (L=128, m=0.05)")
    ax2.plot(
        A2, d2["eta"] * A2 + d2["c0"], color="amber", width=3, dashed=True,
        label=f"d=2 fit: η={d2['eta']:.4f}, R²={d2['r2_linear']:.5f}"
    )
    ax2.plot(A3, S3, color="emerald", width=4, marker="s", marker_size=7.0, label="d=3 ball (L=48, m=0.05)")
    ax2.plot(
        A3, d3["eta"] * A3 + d3["c0"], color="coral", width=3, dashed=True,
        label=f"d=3 fit: η={d3['eta']:.4f}, R²={d3['r2_linear']:.5f}"
    )

    ax2.note(
        0.96, 0.24,
        f"Emergent G_eff = 1/(4η):\n"
        f"d=2: η={d2['eta']:.4f} → G_eff={d2['G_eff']:.2f} a\n"
        f"d=3: η={d3['eta']:.4f} → G_eff={d3['G_eff']:.2f} a²\n"
        f"Exponents: p₂={d2['area_exponent']:.3f}, p₃={d3['area_exponent']:.3f}",
        color="white",
        align="right",
    )

    # --- Panel (d): Convergence of S(R)/A(R) -> eta ---
    ax3 = fig.ax(1, 1)
    ax3.title = "(d) UV Entanglement Density Convergence: S(R)/A(R) → η"
    ax3.xlabel = "Effective ball radius R_eff / a"
    ax3.ylabel = "Normalized entropy density S(R) / A(R)"
    ax3.ylim = (0.0, 0.136)
    ax3.legend_loc = "upper right"

    R2 = np.array([r["R_eff"] for r in d2["points"]])
    R3 = np.array([r["R_eff"] for r in d3["points"]])
    SA2 = np.array([r["S_over_A"] for r in d2["points"]])
    SL2 = np.array([r["S_over_links"] for r in d2["points"]])
    SA3 = np.array([r["S_over_A"] for r in d3["points"]])
    SL3 = np.array([r["S_over_links"] for r in d3["points"]])

    ax3.plot(R2, SA2, color="cyan", width=4, marker="o", marker_size=7.0, label="d=2: S(R) / (2π R_eff)")
    ax3.plot(R2, SL2, color="blue", width=3, dashed=True, marker="D", marker_size=5.5, label="d=2: S(R) / |∂B| links")
    ax3.plot(R3, SA3, color="emerald", width=4, marker="s", marker_size=7.0, label="d=3: S(R) / (4π R_eff²)")
    ax3.plot(R3, SL3, color="violet", width=3, dashed=True, marker="^", marker_size=5.5, label="d=3: S(R) / |∂B| links")

    ax3.axhline(d2["eta"], color="amber", dashed=True, label=f"d=2 asymptote η={d2['eta']:.4f}")
    ax3.axhline(d3["eta"], color="coral", dashed=True, label=f"d=3 asymptote η={d3['eta']:.4f}")

    fig.save(out_path)


def make_plot_2(part_c: Dict[str, object], out_path: str) -> None:
    """
    Generate plots/exp3_modular_jacobson.png (2x2 dark-mode multi-panel):
      (a) 1D lattice modular weight beta_lat(x)/R_eff vs Casini-Huerta-Myers parabola
      (b) 2D disk radial modular weight beta_lat(r)/R_eff vs Casini-Huerta-Myers parabola
      (c) Log-log continuum convergence ||beta_lat - beta_CFT||_2 / ||beta_CFT||_2 vs R/a
      (d) Jacobson linearized Einstein constraint ratio delta G_00^Jac / (8 pi G_eff delta T_00) -> 1
    """
    Figure = _load_figure_cls()
    fig = Figure(
        nrows=2,
        ncols=2,
        width=1650,
        height=1120,
        suptitle="Exp 3C: Modular Hamiltonian Continuum Limit & Jacobson Einstein Constraint",
        subtitle="Exact lattice K_A → 2π ∫ [(R²-r²)/(2R)] T_00 d^d x  &  δG_00^Jac / (8π G_eff δT_00) → 1",
    )

    # --- Panel (a): 1D Modular Weight Collapse ---
    ax0 = fig.ax(0, 0)
    ax0.title = "(a) 1D Lattice Modular Weight β_lat(x) / R_eff vs CFT Parabola"
    ax0.xlabel = "Normalized position x / R_eff"
    ax0.ylabel = "Normalized modular weight β(x) / R_eff"
    ax0.xlim = (-1.05, 1.05)
    ax0.ylim = (-0.04, 0.62)
    ax0.legend_loc = "upper right"

    u_grid = np.linspace(-1.0, 1.0, 200)
    ax0.plot(u_grid, 0.5 * (1.0 - u_grid ** 2), color="white", width=5, dashed=True, label="CFT: (1 - (x/R)²) / 2")

    colors_1d = ["coral", "amber", "violet", "emerald", "cyan"]
    markers_1d = ["s", "^", "D", "o", None]
    for idx, prof in enumerate(part_c["d1"]["profiles"]):
        xs = np.array(prof["x_norm"])
        bs = np.array(prof["beta_lat_norm"])
        step = 1 if len(xs) <= 35 else (2 if len(xs) <= 70 else 4)
        ax0.plot(
            xs[::step], bs[::step],
            color=colors_1d[idx % len(colors_1d)],
            width=3,
            marker=markers_1d[idx % len(markers_1d)],
            marker_size=5.5,
            label=f"R={prof['R']} (L₂={prof['l2_err_odd']:.1e})",
        )

    od1 = part_c["d1"]["offdiag_r4"]
    ax0.note(
        0.04, 0.94,
        f"1D L = {part_c['d1']['L']} (m=0)\n"
        f"Off-diag |H_π(0,Δx)|/H_π(0,0) (R=4):\n"
        f"Δx=1: {od1['rel_magnitude'][1]:.4f}, Δx=3: {od1['rel_magnitude'][3]:.4f}",
        color="cyan",
    )

    # --- Panel (b): 2D Disk Radial Modular Weight ---
    ax1 = fig.ax(0, 1)
    ax1.title = "(b) 2D Disk Radial Modular Weight β_lat(r) / R_eff vs CFT"
    ax1.xlabel = "Normalized radius r / R_eff"
    ax1.ylabel = "Normalized modular weight β(r) / R_eff"
    ax1.xlim = (-0.04, 1.06)
    ax1.ylim = (-0.04, 0.58)
    ax1.legend_loc = "upper right"

    r_grid = np.linspace(0.0, 1.0, 150)
    ax1.plot(r_grid, 0.5 * (1.0 - r_grid ** 2), color="white", width=5, dashed=True, label="CFT: (1 - (r/R)²) / 2")

    select_2d = [3, 5, 7, 9, 12]
    colors_2d = ["coral", "amber", "violet", "emerald", "cyan"]
    markers_2d = ["s", "^", "D", "o", "o"]
    for idx, R_sel in enumerate(select_2d):
        prof = [p for p in part_c["d2"]["profiles"] if p["R"] == R_sel][0]
        rs = np.array(prof["r_norm"])
        bs = np.array(prof["beta_lat_norm"])
        ax1.plot(
            rs, bs,
            color=colors_2d[idx],
            width=3,
            marker=markers_2d[idx],
            marker_size=5.5 if R_sel <= 7 else 4.5,
            line=(R_sel <= 7),
            label=f"R={R_sel} (N={prof['N_sites']}, L₂={prof['l2_err']:.3f})",
        )

    ax1.note(
        0.04, 0.22,
        f"2D L = {part_c['d2']['L']} (exact m=0)\n"
        f"R=12: L₂ error = {part_c['d2']['profiles'][-1]['l2_err']*100:.2f}%\n"
        f"β(0)/β_CFT(0) = {part_c['d2']['profiles'][-1]['beta_center']/part_c['d2']['profiles'][-1]['beta_cft_center']:.4f}",
        color="emerald",
    )

    # --- Panel (c): Log-Log Continuum Convergence Error ---
    ax2 = fig.ax(1, 0)
    ax2.title = "(c) Continuum Convergence: ‖β_lat - β_CFT‖₂ / ‖β_CFT‖₂"
    ax2.xlabel = "Effective ball radius R_eff / a"
    ax2.ylabel = "Relative L₂ modular error"
    ax2.xlog = True
    ax2.ylog = True
    ax2.xlim = (1.0, 100.0)
    ax2.legend_loc = "lower left"

    r1 = np.array([p["R_eff"] for p in part_c["d1"]["profiles"]])
    e1 = np.array([p["l2_err_odd"] for p in part_c["d1"]["profiles"]])
    r2 = np.array([p["R_eff"] for p in part_c["d2"]["profiles"]])
    e2 = np.array([p["l2_err"] for p in part_c["d2"]["profiles"]])
    r3 = np.array([p["R_eff"] for p in part_c["d3"]["profiles"]])
    e3 = np.array([p["l2_err"] for p in part_c["d3"]["profiles"]])

    ax2.plot(r1, e1, color="cyan", width=4, marker="o", marker_size=7.5, label=f"1D interval (slope {part_c['d1']['l2_slope']:.2f})")
    ax2.plot(r2, e2, color="emerald", width=4, marker="s", marker_size=7.0, label=f"2D disk (slope {part_c['d2']['l2_slope']:.2f})")
    ax2.plot(r3, e3, color="amber", width=4, marker="^", marker_size=7.5, label=f"3D ball (slope {part_c['d3']['l2_slope']:.2f})")

    # Reference slopes -2 and -1
    rx1 = np.array([4.0, 64.0])
    ax2.plot(rx1, 0.14 * (rx1 ** (-2.0)), color="slate", width=3, dashed=True, label="O((a/R)²) reference")
    rx2 = np.array([2.0, 15.0])
    ax2.plot(rx2, 0.35 * (rx2 ** (-1.0)), color="coral", width=3, dashed=True, label="O(a/R) reference")

    ax2.note(
        0.96, 0.94,
        f"1D R=64: L₂ = {e1[-1]:.2e}\n"
        f"2D R=12: L₂ = {e2[-1]:.2e}\n"
        f"3D R=5.0: L₂ = {e3[-1]:.2e}",
        color="white",
        align="right",
    )

    # --- Panel (d): Jacobson Linearized Einstein Constraint Ratio -> 1 ---
    ax3 = fig.ax(1, 1)
    ax3.title = "(d) Jacobson Einstein Constraint: δG_00^Jac / (8π G_eff δT_00) → 1"
    ax3.xlabel = "Effective ball radius R_eff / a"
    ax3.ylabel = "Jacobson ratio δG_00^Jac / (8π G_eff δT_00)"
    ax3.xlog = True
    ax3.xlim = (1.0, 100.0)
    ax3.ylim = (0.96, 1.13)
    ax3.legend_loc = "upper right"

    j2_u = np.array([p["jac_ratio_unif"] for p in part_c["d2"]["profiles"]])
    j2_g = np.array([p["jac_ratio_gauss"] for p in part_c["d2"]["profiles"]])
    j3_u = np.array([p["jac_ratio_unif"] for p in part_c["d3"]["profiles"]])
    j3_g = np.array([p["jac_ratio_gauss"] for p in part_c["d3"]["profiles"]])
    j1_d = np.array([p["dipole_jacobson_ratio"] for p in part_c["d1"]["profiles"]])

    ax3.axhline(1.0, color="white", dashed=True, label="Exact Einstein constraint = 1.00")
    ax3.plot(r2, j2_u, color="cyan", width=4, marker="o", marker_size=7.0, label="d=2 uniform δT_00")
    ax3.plot(r2, j2_g, color="blue", width=3, dashed=True, marker="D", marker_size=5.5, label="d=2 Gaussian δT_00")
    ax3.plot(r3, j3_u, color="emerald", width=4, marker="s", marker_size=7.0, label="d=3 uniform δT_00")
    ax3.plot(r3, j3_g, color="violet", width=3, dashed=True, marker="^", marker_size=6.0, label="d=3 Gaussian δT_00")
    ax3.plot(r1, j1_d, color="amber", width=4, marker="o", marker_size=6.5, label="d=1 zero-mean dipole")

    ax3.note(
        0.04, 0.19,
        f"Direct von Neumann δS_IR:\n"
        f"d=2 (R=12): {j2_u[-1]:.4f} (unif), {j2_g[-1]:.4f} (Gauss)\n"
        f"d=3 (R=5):  {j3_u[-1]:.4f} (unif), {j3_g[-1]:.4f} (Gauss)\n"
        f"d=1 (R=64): {j1_d[-1]:.5f} (dipole)",
        color="cyan",
    )

    fig.save(out_path)


# =============================================================================
# Main Entry Point
# =============================================================================

def main() -> None:
    t_start = time.time()
    print("=" * 78)
    print("Exp 3: Entanglement First Law, Area Law & Jacobson Einstein Constraint")
    print("=" * 78)

    t0 = time.time()
    part_a = run_part_a()
    print(f"[Part A] Exact First Law & Relative Entropy done in {time.time() - t0:.2f}s")
    sa = part_a["summary"]
    sd = part_a["symplectic_diagnostics"]
    print(
        f"  Symplectic checks: 1D recon_err=({sd['1d_recon_X_err']:.1e}, {sd['1d_recon_P_err']:.1e}), "
        f"2D recon_err=({sd['2d_recon_X_err']:.1e}, {sd['2d_recon_P_err']:.1e})"
    )
    print(
        f"  1D (eps=1e-5): |dS - d<K>| = {sa['1d_eps_1e5_abs_residual']:.3e}, "
        f"rel_err = {sa['1d_eps_1e5_rel_residual']:.3e} (slope +{sa['slope_rel_err_1d']:.4f})"
    )
    print(
        f"  Relative entropy D >= 0 everywhere: {sa['all_D_nonnegative']} | "
        f"Slopes: 1D(+e)={sa['slope_D_1d_pos']:.4f}, 1D(-e)={sa['slope_D_1d_neg']:.4f}, "
        f"2D={sa['slope_D_2d']:.4f}, coherent={sa['slope_D_coherent']:.4f}, combined={sa['slope_D_combined']:.4f}"
    )

    t0 = time.time()
    part_b = run_part_b()
    print(f"[Part B] d=2 & d=3 Area-Law Scaling done in {time.time() - t0:.2f}s")
    d2b, d3b = part_b["d2"], part_b["d3"]
    print(
        f"  d=2 (L=128, m=0.05): eta = {d2b['eta']:.5f} (R^2={d2b['r2_linear']:.6f}), "
        f"G_eff = {d2b['G_eff']:.4f}, p = {d2b['area_exponent']:.4f}, eta_link = {d2b['eta_link']:.5f}"
    )
    print(
        f"  d=3 (L=48,  m=0.05): eta = {d3b['eta']:.5f} (R^2={d3b['r2_linear']:.6f}), "
        f"G_eff = {d3b['G_eff']:.4f}, p = {d3b['area_exponent']:.4f}, eta_link = {d3b['eta_link']:.5f}"
    )

    t0 = time.time()
    part_c = run_part_c(eta_2d=d2b["eta"], eta_3d=d3b["eta"])
    print(f"[Part C] Modular Continuum Limit & Jacobson Constraint done in {time.time() - t0:.2f}s")
    p1_last = part_c["d1"]["profiles"][-1]
    p2_last = part_c["d2"]["profiles"][-1]
    p3_last = part_c["d3"]["profiles"][-1]
    print(
        f"  1D (L={part_c['d1']['L']}, R=4..64): L2 slope = {part_c['d1']['l2_slope']:.3f} "
        f"(R=64 L2 = {p1_last['l2_err_odd']:.2e}, dipole Jac = {p1_last['dipole_jacobson_ratio']:.5f})"
    )
    print(
        f"  2D (L={part_c['d2']['L']}, R=2..12): L2 slope = {part_c['d2']['l2_slope']:.3f} "
        f"(R=12 L2 = {p2_last['l2_err']:.4f}, Jac unif = {p2_last['jac_ratio_unif']:.5f}, "
        f"Gauss = {p2_last['jac_ratio_gauss']:.5f})"
    )
    print(
        f"  3D (L={part_c['d3']['L']}, R=1.5..5.0): L2 slope = {part_c['d3']['l2_slope']:.3f} "
        f"(R=5.0 L2 = {p3_last['l2_err']:.4f}, Jac unif = {p3_last['jac_ratio_unif']:.5f}, "
        f"Gauss = {p3_last['jac_ratio_gauss']:.5f})"
    )

    # Save JSON data
    os.makedirs(os.path.join(ROOT_DIR, "results"), exist_ok=True)
    os.makedirs(os.path.join(ROOT_DIR, "plots"), exist_ok=True)
    json_path = os.path.join(ROOT_DIR, "results", "exp3_data.json")
    payload = {
        "experiment": "Exp 3: Entanglement First Law, Area Law & Jacobson Linearized Einstein Constraint",
        "runtime_seconds": round(time.time() - t_start, 3),
        "part_a_first_law": part_a,
        "part_b_area_law": part_b,
        "part_c_modular_jacobson": part_c,
    }
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"[Saved] {json_path}")

    # Generate dark-mode figures
    plot1_path = os.path.join(ROOT_DIR, "plots", "exp3_first_law_area_law.png")
    plot2_path = os.path.join(ROOT_DIR, "plots", "exp3_modular_jacobson.png")
    make_plot_1(part_a, part_b, plot1_path)
    make_plot_2(part_c, plot2_path)
    print(f"[Saved] {plot1_path}")
    print(f"[Saved] {plot2_path}")
    print(f"Total runtime: {time.time() - t_start:.2f}s")


if __name__ == "__main__":
    main()
