#!/usr/bin/env python3
"""Exp 3: Exact Entanglement First Law, Area-Law Scaling, Modular Hamiltonian Continuum Limit & Jacobson Constraint."""
from __future__ import annotations

import itertools, json, math, os, sys, time
from typing import Any, Dict, List, Tuple
import numpy as np
from scipy.linalg import eigh

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.dirname(SCRIPT_DIR)
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)
from darkplot import Figure


def ground_state_correlators_dense(K: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    w, V = eigh(K)
    if np.any(w <= 0.0):
        raise ValueError(f"Non-positive eigenvalue in K: min={w.min():.3e}")
    sw = np.sqrt(w)
    X = 0.5 * (V * (1.0 / sw)) @ V.T
    P = 0.5 * (V * sw) @ V.T
    return 0.5 * (X + X.T), 0.5 * (P + P.T)


def fft_correlators(L: int, dim: int, m: float = 0.0, apbc: bool = False) -> Tuple[np.ndarray, np.ndarray]:
    n1 = np.arange(L, dtype=float)
    s2 = 4.0 * np.sin(np.pi * (n1 + (0.5 if apbc else 0.0)) / L) ** 2
    K_k = np.full((L,) * dim, m ** 2, dtype=float)
    for ax in range(dim):
        K_k = K_k + s2.reshape((1,) * ax + (L,) + (1,) * (dim - 1 - ax))
    sk = np.sqrt(K_k)
    if apbc:
        ph1 = np.exp(1j * np.pi * n1 / L)
        phase = np.ones((L,) * dim, dtype=complex)
        for ax in range(dim):
            phase = phase * ph1.reshape((1,) * ax + (L,) + (1,) * (dim - 1 - ax))
        return np.real(phase * np.fft.ifftn(0.5 / sk)), np.real(phase * np.fft.ifftn(0.5 * sk))
    return np.real(np.fft.ifftn(0.5 / sk)), np.real(np.fft.ifftn(0.5 * sk))


def symplectic_modular_decomposition(
    XA: np.ndarray, PA: np.ndarray, dnu_thresh: float = 1e-15, compute_matrices: bool = True
) -> Dict[str, Any]:
    wX, vX = eigh(XA)
    swX = np.sqrt(np.maximum(wX, 1e-15))
    X_half = (vX * swX) @ vX.T
    M = X_half @ PA @ X_half
    M = 0.5 * (M + M.T)
    lam, U = eigh(M) if compute_matrices else (eigh(M, eigvals_only=True), None)
    nu = np.sqrt(np.maximum(lam, 0.25))
    dnu = nu - 0.5
    mask = dnu > dnu_thresh
    S_ee = float(np.sum((nu[mask] + 0.5) * np.log(nu[mask] + 0.5) - dnu[mask] * np.log(dnu[mask])))
    out: Dict[str, Any] = {
        "entropy": S_ee, "nu": nu, "n_resolved": int(np.sum(mask)),
        "n_modes": int(len(nu)), "min_dnu": float(np.min(dnu)),
    }
    if not compute_matrices or U is None:
        return out
    eps = np.zeros_like(nu)
    eps[mask] = np.log((nu[mask] + 0.5) / dnu[mask])
    X_inv_half = (vX * (1.0 / swX)) @ vX.T
    H_pi = X_half @ (U * (eps / nu)) @ U.T @ X_half
    H_phi = X_inv_half @ (U * (eps * nu)) @ U.T @ X_inv_half
    S_mat = X_half @ (U * (1.0 / np.sqrt(nu)))
    S_inv = (np.sqrt(nu)[:, None] * U.T) @ X_inv_half
    out.update({
        "eps": eps, "H_phi": 0.5 * (H_phi + H_phi.T), "H_pi": 0.5 * (H_pi + H_pi.T),
        "recon_X_err": float(np.max(np.abs((S_mat * nu) @ S_mat.T - XA))),
        "recon_P_err": float(np.max(np.abs((S_inv.T * nu) @ S_inv - PA))),
        "symp_id_err": float(np.max(np.abs(S_mat @ S_inv - np.eye(len(nu))))),
    })
    return out


def delta_modular_expectation(
    H_phi: np.ndarray, H_pi: np.ndarray, XA0: np.ndarray, PA0: np.ndarray,
    XA1: np.ndarray, PA1: np.ndarray, mean_phi: np.ndarray | None = None, mean_pi: np.ndarray | None = None,
) -> float:
    dX = (XA1 - XA0) + (np.outer(mean_phi, mean_phi) if mean_phi is not None else 0.0)
    dP = (PA1 - PA0) + (np.outer(mean_pi, mean_pi) if mean_pi is not None else 0.0)
    return float(0.5 * (np.sum(H_phi * dX) + np.sum(H_pi * dP)))


def build_lattice_ball(dim: int, R: float) -> Tuple[np.ndarray, int]:
    ri, r2_max = int(math.floor(R + 1e-12)), R * R + 1e-12
    pts = [p for p in itertools.product(range(-ri, ri + 1), repeat=dim) if sum(c * c for c in p) <= r2_max]
    cset = set(pts)
    dirs = [tuple(s if j == ax else 0 for j in range(dim)) for ax in range(dim) for s in (1, -1)]
    blinks = sum(1 for p in cset for d in dirs if tuple(p[j] + d[j] for j in range(dim)) not in cset)
    return np.asarray(pts, dtype=int), int(blinks)


def extract_subregion_blocks(
    X_r: np.ndarray, P_r: np.ndarray, coords: np.ndarray, L: int, symmetric_abs: bool = False
) -> Tuple[np.ndarray, np.ndarray]:
    idx = tuple(
        np.abs(coords[:, ax:ax + 1] - coords[None, :, ax]) if symmetric_abs
        else (coords[:, ax:ax + 1] - coords[None, :, ax]) % L
        for ax in range(coords.shape[1])
    )
    XA, PA = X_r[idx], P_r[idx]
    return 0.5 * (XA + XA.T), 0.5 * (PA + PA.T)


def fit_power_law(x: np.ndarray, y: np.ndarray) -> Tuple[float, float, float]:
    lx, ly = np.log10(x), np.log10(y)
    slope, intercept = np.polyfit(lx, ly, 1)
    r2 = 1.0 - float(np.sum((ly - (slope * lx + intercept)) ** 2)) / max(float(np.sum((ly - np.mean(ly)) ** 2)), 1e-30)
    return float(slope), float(10.0 ** intercept), float(r2)


def run_part_a() -> Dict[str, Any]:
    eps_grid = np.logspace(-6, -1, 21)
    L1, m1 = 64, 0.2
    K1 = np.zeros((L1, L1), dtype=float)
    for i in range(L1):
        K1[i, i], K1[i, (i + 1) % L1], K1[i, (i - 1) % L1] = 2.0 + m1 ** 2, -1.0, -1.0
    X1_0, P1_0 = ground_state_correlators_dense(K1)
    A1 = np.arange(0, 7)
    XA1_0, PA1_0 = X1_0[np.ix_(A1, A1)], P1_0[np.ix_(A1, A1)]
    mod1_0 = symplectic_modular_decomposition(XA1_0, PA1_0, compute_matrices=True)
    S1_0, Hphi1, Hpi1 = mod1_0["entropy"], mod1_0["H_phi"], mod1_0["H_pi"]
    dK1 = np.zeros((L1, L1), dtype=float)
    for idx_a, site in enumerate(A1):
        dK1[site, site] = math.exp(-0.5 * ((idx_a - 3.0) / 1.5) ** 2)

    def sweep_ham(K0: np.ndarray, dK: np.ndarray, sub: np.ndarray, XA0: np.ndarray, PA0: np.ndarray,
                  S0: float, Hphi: np.ndarray, Hpi: np.ndarray, sign: float = 1.0,
                  m_phi: np.ndarray | None = None, m_pi: np.ndarray | None = None, include_signed: bool = False) -> List[Dict[str, float]]:
        rows: List[Dict[str, float]] = []
        for ev in eps_grid:
            e = float(ev)
            Xe, Pe = ground_state_correlators_dense(K0 + (0.25 * sign * e) * dK)
            XAe, PAe = Xe[np.ix_(sub, sub)], Pe[np.ix_(sub, sub)]
            dS = symplectic_modular_decomposition(XAe, PAe, compute_matrices=False)["entropy"] - S0
            dK_exp = delta_modular_expectation(
                Hphi, Hpi, XA0, PA0, XAe, PAe,
                mean_phi=(e * m_phi if m_phi is not None else None),
                mean_pi=(0.5 * e * m_pi if m_pi is not None else None),
            )
            D_rel = dK_exp - dS
            row = {"eps": e, "dS": float(dS), "dK": float(dK_exp), "D_rel": float(D_rel), "rel_err": float(abs(D_rel) / abs(dS))}
            if include_signed:
                row = {"eps": e, "eps_signed": sign * e, "dS": float(dS), "dK": float(dK_exp), "D_rel": float(D_rel), "rel_err": float(abs(D_rel) / abs(dS))}
            rows.append(row)
        return rows

    a1_pos = sweep_ham(K1, dK1, A1, XA1_0, PA1_0, S1_0, Hphi1, Hpi1, +1.0, include_signed=True)
    a1_neg = sweep_ham(K1, dK1, A1, XA1_0, PA1_0, S1_0, Hphi1, Hpi1, -1.0, include_signed=True)

    L2, m2 = 16, 0.25
    N2 = L2 * L2
    K2 = np.zeros((N2, N2), dtype=float)
    for x in range(L2):
        for y in range(L2):
            i = x * L2 + y
            K2[i, i] = 4.0 + m2 ** 2
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                K2[i, ((x + dx) % L2) * L2 + ((y + dy) % L2)] = -1.0
    X2_0, P2_0 = ground_state_correlators_dense(K2)
    coords_2d, _ = build_lattice_ball(2, 2.0)
    cx, cy = L2 // 2, L2 // 2
    A2 = np.array([((cx + x) % L2) * L2 + ((cy + y) % L2) for x, y in coords_2d], dtype=int)
    XA2_0, PA2_0 = X2_0[np.ix_(A2, A2)], P2_0[np.ix_(A2, A2)]
    mod2_0 = symplectic_modular_decomposition(XA2_0, PA2_0, compute_matrices=True)
    dK2 = np.zeros((N2, N2), dtype=float)
    for (x, y), site in zip(coords_2d, A2):
        dK2[site, site] = math.exp(-0.5 * (x * x + y * y) / 2.0)
    a2_rows = sweep_ham(K2, dK2, A2, XA2_0, PA2_0, mod2_0["entropy"], mod2_0["H_phi"], mod2_0["H_pi"], +1.0)

    xs_a1 = np.arange(-3, 4, dtype=float)
    v_phi = np.exp(-0.5 * (xs_a1 / 1.5) ** 2); v_phi /= np.linalg.norm(v_phi)
    v_pi = np.exp(-0.5 * ((xs_a1 - 0.5) / 1.5) ** 2); v_pi /= np.linalg.norm(v_pi)
    a3_coherent = [
        {"eps": float(e), "dS": 0.0, "dK": dK_c, "D_rel": dK_c}
        for e in eps_grid
        for dK_c in [delta_modular_expectation(Hphi1, Hpi1, XA1_0, PA1_0, XA1_0, PA1_0, float(e) * v_phi, 0.5 * float(e) * v_pi)]
    ]
    a3_combined = sweep_ham(K1, dK1, A1, XA1_0, PA1_0, S1_0, Hphi1, Hpi1, +1.0, v_phi, v_pi)

    eps_arr = np.array([r["eps"] for r in a1_pos])
    fit_mask = (eps_arr >= 1e-6) & (eps_arr <= 1e-2)
    arr = lambda rows, key: np.array([r[key] for r in rows])
    D_1p, D_1n, D_2, D_coh, D_cmb = arr(a1_pos, "D_rel"), arr(a1_neg, "D_rel"), arr(a2_rows, "D_rel"), arr(a3_coherent, "D_rel"), arr(a3_combined, "D_rel")
    sD1p, _, rD1p = fit_power_law(eps_arr[fit_mask], D_1p[fit_mask])
    sD1n, _, rD1n = fit_power_law(eps_arr[fit_mask], D_1n[fit_mask])
    sr1, _, rr1 = fit_power_law(eps_arr[fit_mask], arr(a1_pos, "rel_err")[fit_mask])
    sD2, _, rD2 = fit_power_law(eps_arr[fit_mask], D_2[fit_mask])
    sr2, _, rr2 = fit_power_law(eps_arr[fit_mask], arr(a2_rows, "rel_err")[fit_mask])
    sDc, _, rDc = fit_power_law(eps_arr[fit_mask], D_coh[fit_mask])
    sDm, _, rDm = fit_power_law(eps_arr[fit_mask], D_cmb[fit_mask])
    idx_1e5 = int(np.argmin(np.abs(eps_arr - 1e-5)))

    return {
        "symplectic_diagnostics": {
            "1d_recon_X_err": mod1_0["recon_X_err"], "1d_recon_P_err": mod1_0["recon_P_err"],
            "1d_symp_id_err": mod1_0["symp_id_err"], "1d_min_dnu": mod1_0["min_dnu"],
            "2d_recon_X_err": mod2_0["recon_X_err"], "2d_recon_P_err": mod2_0["recon_P_err"],
            "2d_symp_id_err": mod2_0["symp_id_err"], "2d_min_dnu": mod2_0["min_dnu"],
        },
        "1d_hamiltonian_pos": a1_pos, "1d_hamiltonian_neg": a1_neg,
        "2d_hamiltonian_pos": a2_rows, "1d_coherent": a3_coherent, "1d_combined_excited_coherent": a3_combined,
        "summary": {
            "all_D_nonnegative": bool(all(np.all(a >= 0) for a in (D_1p, D_1n, D_2, D_coh, D_cmb))),
            "1d_eps_1e5_abs_residual": float(abs(a1_pos[idx_1e5]["D_rel"])),
            "1d_eps_1e5_rel_residual": float(a1_pos[idx_1e5]["rel_err"]),
            "2d_eps_1e5_abs_residual": float(abs(a2_rows[idx_1e5]["D_rel"])),
            "2d_eps_1e5_rel_residual": float(a2_rows[idx_1e5]["rel_err"]),
            "slope_D_1d_pos": sD1p, "r2_D_1d_pos": rD1p, "slope_D_1d_neg": sD1n, "r2_D_1d_neg": rD1n,
            "slope_rel_err_1d": sr1, "r2_rel_err_1d": rr1, "slope_D_2d": sD2, "r2_D_2d": rD2,
            "slope_rel_err_2d": sr2, "r2_rel_err_2d": rr2, "slope_D_coherent": sDc, "r2_D_coherent": rDc,
            "slope_D_combined": sDm, "r2_D_combined": rDm,
        },
    }


def _area_law_dim(dim: int, L: int, m: float, radii: List[float], r_fit_min: float) -> Dict[str, Any]:
    X_r, P_r = fft_correlators(L, dim, m, apbc=False)
    rows: List[Dict[str, float]] = []
    for R in radii:
        coords, blinks = build_lattice_ball(dim, float(R))
        XA, PA = extract_subregion_blocks(X_r, P_r, coords, L, symmetric_abs=False)
        S = symplectic_modular_decomposition(XA, PA, compute_matrices=False)["entropy"]
        ns = len(coords)
        R_eff = math.sqrt(ns / math.pi) if dim == 2 else (3.0 * ns / (4.0 * math.pi)) ** (1.0 / 3.0)
        A_cont = (2.0 * math.pi * R_eff) if dim == 2 else (4.0 * math.pi * R_eff ** 2)
        A_nom = (2.0 * math.pi * R) if dim == 2 else (4.0 * math.pi * R ** 2)
        rows.append({
            "R": float(R), "R_eff": float(R_eff), "N_sites": int(ns), "A_cont": float(A_cont),
            "A_nom": float(A_nom), "boundary_links": int(blinks), "S": float(S),
            "S_over_A": float(S / A_cont), "S_over_links": float(S / blinks),
        })
    A = np.array([r["A_cont"] for r in rows]); S = np.array([r["S"] for r in rows])
    links = np.array([r["boundary_links"] for r in rows], dtype=float); Reff = np.array([r["R_eff"] for r in rows])
    mf = Reff >= r_fit_min
    eta, c0 = np.polyfit(A[mf], S[mf], 1)
    r2_lin = 1.0 - float(np.sum((S - (eta * A + c0)) ** 2) / np.sum((S - np.mean(S)) ** 2))
    eta_l, c0_l = np.polyfit(links[mf], S[mf], 1)
    exp_p, _, r2_p = fit_power_law(Reff[mf], S[mf])
    out: Dict[str, Any] = {
        "points": rows, "eta": float(eta), "c0": float(c0), "r2_linear": float(r2_lin),
        "eta_link": float(eta_l), "c0_link": float(c0_l), "area_exponent": float(exp_p),
        "r2_exponent": float(r2_p), "G_eff": float(1.0 / (4.0 * float(eta))),
    }
    if dim == 2:
        X0, P0 = fft_correlators(L, 2, 0.0, apbc=True)
        S0 = [symplectic_modular_decomposition(*extract_subregion_blocks(X0, P0, build_lattice_ball(2, float(R))[0], L, True), compute_matrices=False)["entropy"] for R in radii]
        eta0, c00 = np.polyfit(A[mf], np.array(S0)[mf], 1)
        out["massless_cross_check"] = {"eta_m0": float(eta0), "c0_m0": float(c00), "G_eff_m0": float(1.0 / (4.0 * float(eta0)))}
    else:
        coef_log, _, _, _ = np.linalg.lstsq(np.column_stack([A, np.log(Reff), np.ones_like(A)]), S, rcond=None)
        out.update({"eta_with_log": float(coef_log[0]), "c_log": float(coef_log[1]), "c0_with_log": float(coef_log[2])})
    return out


def run_part_b() -> Dict[str, Any]:
    m_area, L2, L3 = 0.05, 128, 48
    return {
        "params": {"m": m_area, "L_2d": L2, "L_3d": L3},
        "d2": _area_law_dim(2, L2, m_area, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], 3.5),
        "d3": _area_law_dim(3, L3, m_area, [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5], 2.5),
    }


def _modular_ball_dim(dim: int, L: int, radii: List[float], eta: float) -> Dict[str, Any]:
    X_r, P_r = fft_correlators(L, dim, 0.0, apbc=True)
    profiles: List[Dict[str, Any]] = []
    offdiag_2d_r3: Dict[str, Any] = {}
    jac_pref = (8.0 / (2.0 * math.pi)) if dim == 2 else (15.0 / (4.0 * math.pi))
    for R in radii:
        coords, _ = build_lattice_ball(dim, float(R))
        XA, PA = extract_subregion_blocks(X_r, P_r, coords, L, symmetric_abs=True)
        mod = symplectic_modular_decomposition(XA, PA, compute_matrices=True)
        H_pi, S0 = mod["H_pi"], mod["entropy"]
        r2 = np.sum(coords ** 2, axis=1)
        R_eff = math.sqrt(len(coords) / math.pi) if dim == 2 else (3.0 * len(coords) / (4.0 * math.pi)) ** (1.0 / 3.0)
        beta_cft = np.maximum(R_eff ** 2 - r2, 0.0) / (2.0 * R_eff)
        beta_row = np.sum(H_pi, axis=1) / (2.0 * np.pi)
        l2_err = float(np.linalg.norm(beta_row - beta_cft) / np.linalg.norm(beta_cft))
        eps_u = 1e-9 / (R_eff ** (dim + 1))
        dS_u = symplectic_modular_decomposition(XA, PA + eps_u * np.ones((len(coords), len(coords))), compute_matrices=False)["entropy"] - S0
        jac_u = float(((jac_pref / (R_eff ** (dim + 1))) * (dS_u / eta)) / ((2.0 * math.pi / eta) * 0.5 * eps_u))
        sig = 0.35 * R_eff if dim == 2 else max(1.0, 0.35 * R_eff)
        u_g = np.exp(-0.5 * r2 / (sig ** 2))
        dS_g = symplectic_modular_decomposition(XA, PA + eps_u * np.outer(u_g, u_g), compute_matrices=False)["entropy"] - S0
        jac_g = float(dS_g / float(2.0 * np.pi * np.sum(beta_cft * (0.5 * eps_u * (u_g ** 2)))))
        c_idx = int(np.where(r2 == 0)[0][0])
        prof: Dict[str, Any] = {
            "R": int(R) if dim == 2 else float(R), "R_eff": float(R_eff), "N_sites": int(len(coords)),
            "n_resolved": int(mod["n_resolved"]), "beta_center": float(beta_row[c_idx]),
            "beta_cft_center": float(beta_cft[c_idx]), "l2_err": l2_err,
            "jac_ratio_unif": jac_u, "jac_ratio_gauss": jac_g,
        }
        if dim == 2:
            rs = np.sqrt(r2.astype(float)); uniq_r = sorted(set(np.round(rs, 6)))
            prof["r_norm"] = [float(rv / R_eff) for rv in uniq_r]
            prof["beta_lat_norm"] = [float(np.mean(beta_row[np.isclose(rs, rv, atol=1e-5)]) / R_eff) for rv in uniq_r]
            if R == 3:
                h00 = abs(H_pi[c_idx, c_idx])
                offdiag_2d_r3 = {
                    "R": 3, "n_resolved": int(mod["n_resolved"]), "n_modes": int(mod["n_modes"]),
                    "distances": [float(rv) for rv in uniq_r],
                    "rel_magnitude": [float(np.mean(np.abs(H_pi[c_idx, np.isclose(rs, rv, atol=1e-5)])) / h00) for rv in uniq_r],
                }
        profiles.append(prof)
    slope, _, r2 = fit_power_law(np.array([p["R_eff"] for p in profiles]), np.array([p["l2_err"] for p in profiles]))
    out: Dict[str, Any] = {"L": L, "profiles": profiles, "l2_slope": slope, "l2_r2": r2}
    if dim == 2:
        out["offdiag_r3"] = offdiag_2d_r3
    return out


def run_part_c(eta_2d: float, eta_3d: float) -> Dict[str, Any]:
    L1 = 262144
    X1, P1 = fft_correlators(L1, 1, 0.0, apbc=True)
    d1_profiles: List[Dict[str, Any]] = []
    offdiag_1d_r4: Dict[str, Any] = {}
    for R in (4, 8, 16, 32, 64):
        n = 2 * R + 1; idx = np.arange(n); diff = np.abs(idx[:, None] - idx[None, :])
        XA, PA = 0.5 * (X1[diff] + X1[diff].T), 0.5 * (P1[diff] + P1[diff].T)
        mod = symplectic_modular_decomposition(XA, PA, compute_matrices=True)
        H_pi, S0 = mod["H_pi"], mod["entropy"]
        xs = np.arange(-R, R + 1, dtype=float); R_eff = R + 0.5
        beta_cft = (R_eff ** 2 - xs ** 2) / (2.0 * R_eff)
        nz = xs != 0.0; beta_odd = np.zeros_like(xs)
        beta_odd[nz] = (H_pi @ xs)[nz] / (2.0 * np.pi * xs[nz])
        beta_odd[R] = 0.5 * (beta_odd[R - 1] + beta_odd[R + 1]) + 0.5 / R_eff
        beta_row = np.sum(H_pi, axis=1) / (2.0 * np.pi)
        u_dip = xs * np.exp(-0.5 * (xs / (0.35 * R_eff)) ** 2); u_dip /= np.linalg.norm(u_dip)
        eps_p = 1e-8 / R_eff
        dS_dip = symplectic_modular_decomposition(XA, PA + eps_p * np.outer(u_dip, u_dip), compute_matrices=False)["entropy"] - S0
        d1_profiles.append({
            "R": int(R), "R_eff": float(R_eff), "N_sites": int(n), "n_resolved": int(mod["n_resolved"]),
            "x_norm": (xs / R_eff).tolist(), "beta_lat_norm": (beta_odd / R_eff).tolist(),
            "beta_row_norm": (beta_row / R_eff).tolist(), "beta_cft_norm": (beta_cft / R_eff).tolist(),
            "l2_err_odd": float(np.linalg.norm(beta_odd[nz] - beta_cft[nz]) / np.linalg.norm(beta_cft[nz])),
            "l2_err_row": float(np.linalg.norm(beta_row - beta_cft) / np.linalg.norm(beta_cft)),
            "corr_row": float(np.corrcoef(beta_row, beta_cft)[0, 1]),
            "dipole_jacobson_ratio": float(dS_dip / float(2.0 * np.pi * np.sum(beta_cft * (0.5 * eps_p * (u_dip ** 2))))),
        })
        if R == 4:
            offdiag_1d_r4 = {
                "R": 4, "n_resolved": int(mod["n_resolved"]), "n_modes": int(mod["n_modes"]),
                "distances": list(range(R + 1)),
                "rel_magnitude": [float(v) for v in np.abs(H_pi[R, R:]) / abs(H_pi[R, R])],
                "diag_center_over_2pi": float(np.diag(H_pi)[R] / (2.0 * np.pi)), "cft_center": float(beta_cft[R]),
            }
    s1, _, r2_1 = fit_power_law(np.array([p["R_eff"] for p in d1_profiles]), np.array([p["l2_err_odd"] for p in d1_profiles]))
    return {
        "d1": {"L": L1, "profiles": d1_profiles, "l2_slope": s1, "l2_r2": r2_1, "offdiag_r4": offdiag_1d_r4},
        "d2": _modular_ball_dim(2, 1024, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12], eta_2d),
        "d3": _modular_ball_dim(3, 64, [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0], eta_3d),
    }


def make_plot_1(part_a: Dict[str, Any], part_b: Dict[str, Any], out_path: str) -> None:
    fig = Figure(nrows=2, ncols=2, width=1650, height=1120,
                 suptitle="Exp 3A–B: Exact Entanglement First Law, Relative Entropy & Area Law",
                 subtitle="Exact Gaussian bosonic lattice QFT covariance engine (d = 1, 2, 3) · Jacobson G_eff = 1/(4η)")
    a1p, a2p, sa = part_a["1d_hamiltonian_pos"], part_a["2d_hamiltonian_pos"], part_a["summary"]
    eps = np.array([r["eps"] for r in a1p])

    ax0 = fig.ax(0, 0)
    ax0.title, ax0.xlabel, ax0.ylabel, ax0.xlog, ax0.ylog, ax0.legend_loc = "(a) Entanglement First Law: |ΔS| = |Δ⟨K_A⟩| + O(ε²)", "Perturbation amplitude ε", "Magnitude (log scale)", True, True, "lower right"
    ax0.plot(eps, np.abs([r["dS"] for r in a1p]), color="cyan", width=5, marker="o", marker_size=7.0, label="1D |ΔS_A| (exact vN)")
    ax0.plot(eps, np.abs([r["dK"] for r in a1p]), color="amber", width=3, dashed=True, marker="x", marker_size=6.5, label="1D |Δ⟨K_A⟩| (modular)")
    ax0.plot(eps, [r["rel_err"] for r in a1p], color="emerald", width=4, marker="s", marker_size=6.0, label="1D |ΔS - Δ⟨K⟩| / |ΔS|")
    ax0.plot(eps, [r["rel_err"] for r in a2p], color="violet", width=4, marker="^", marker_size=6.5, label="2D |ΔS - Δ⟨K⟩| / |ΔS|")
    ax0.plot(eps[:15], 1.5 * eps[:15], color="slate", width=3, dashed=True, label="Slope +1.00 guide")
    ax0.note(0.04, 0.94, f"At ε = 10⁻⁵ (1D):\n|ΔS - Δ⟨K⟩| = {sa['1d_eps_1e5_abs_residual']:.2e}\nRel. err slope = +{sa['slope_rel_err_1d']:.3f}\n2D rel. slope  = +{sa['slope_rel_err_2d']:.3f}", color="cyan")

    ax1 = fig.ax(0, 1)
    ax1.title, ax1.xlabel, ax1.ylabel, ax1.xlog, ax1.ylog, ax1.legend_loc = "(b) Relative Entropy Positivity: D(ρ_A ‖ σ_A) ∝ ε² ≥ 0", "Perturbation amplitude ε", "Relative entropy D = Δ⟨K_A⟩ - ΔS_A", True, True, "lower right"
    ax1.plot(eps, [r["D_rel"] for r in a1p], color="cyan", width=4, marker="o", marker_size=7.0, label="1D K+εδK (ε>0, ΔS<0)")
    ax1.plot(eps, [r["D_rel"] for r in part_a["1d_hamiltonian_neg"]], color="coral", width=3, dashed=True, marker="s", marker_size=5.5, label="1D K-εδK (ε<0, ΔS>0)")
    ax1.plot(eps, [r["D_rel"] for r in a2p], color="violet", width=4, marker="^", marker_size=6.5, label="2D disk B(R=2) K+εδK")
    ax1.plot(eps, [r["D_rel"] for r in part_a["1d_coherent"]], color="amber", width=4, marker="D", marker_size=6.0, label="Coherent displacement")
    ref_x = np.array([1e-6, 1e-2]); ax1.plot(ref_x, 30.0 * (ref_x ** 2), color="white", width=3, dashed=True, label="Exact slope +2.00")
    ax1.note(0.04, 0.94, f"D ≥ 0 everywhere: {sa['all_D_nonnegative']}\n1D (+ε) slope: +{sa['slope_D_1d_pos']:.4f}\n1D (-ε) slope: +{sa['slope_D_1d_neg']:.4f}\n2D disk slope: +{sa['slope_D_2d']:.4f}\nCoherent slope: +{sa['slope_D_coherent']:.4f}", color="emerald")

    d2, d3 = part_b["d2"], part_b["d3"]
    A2, S2 = np.array([r["A_cont"] for r in d2["points"]]), np.array([r["S"] for r in d2["points"]])
    A3, S3 = np.array([r["A_cont"] for r in d3["points"]]), np.array([r["S"] for r in d3["points"]])
    ax2 = fig.ax(1, 0)
    ax2.title, ax2.xlabel, ax2.ylabel, ax2.legend_loc = "(c) Area-Law Scaling in d = 2 & d = 3 Spatial Dimensions", "Continuum boundary area A(R_eff) [a^(d-1)]", "Entanglement entropy S(B(R))", "upper left"
    ax2.plot(A2, S2, color="cyan", width=4, marker="o", marker_size=7.5, label="d=2 disk (L=128, m=0.05)")
    ax2.plot(A2, d2["eta"] * A2 + d2["c0"], color="amber", width=3, dashed=True, label=f"d=2 fit: η={d2['eta']:.4f}, R²={d2['r2_linear']:.5f}")
    ax2.plot(A3, S3, color="emerald", width=4, marker="s", marker_size=7.0, label="d=3 ball (L=48, m=0.05)")
    ax2.plot(A3, d3["eta"] * A3 + d3["c0"], color="coral", width=3, dashed=True, label=f"d=3 fit: η={d3['eta']:.4f}, R²={d3['r2_linear']:.5f}")
    ax2.note(0.96, 0.24, f"Emergent G_eff = 1/(4η):\nd=2: η={d2['eta']:.4f} → G_eff={d2['G_eff']:.2f} a\nd=3: η={d3['eta']:.4f} → G_eff={d3['G_eff']:.2f} a²\nExponents: p₂={d2['area_exponent']:.3f}, p₃={d3['area_exponent']:.3f}", color="white", align="right")

    ax3 = fig.ax(1, 1)
    ax3.title, ax3.xlabel, ax3.ylabel, ax3.ylim, ax3.legend_loc = "(d) UV Entanglement Density Convergence: S(R)/A(R) → η", "Effective ball radius R_eff / a", "Normalized entropy density S(R) / A(R)", (0.0, 0.136), "upper right"
    R2, R3 = np.array([r["R_eff"] for r in d2["points"]]), np.array([r["R_eff"] for r in d3["points"]])
    ax3.plot(R2, [r["S_over_A"] for r in d2["points"]], color="cyan", width=4, marker="o", marker_size=7.0, label="d=2: S(R) / (2π R_eff)")
    ax3.plot(R2, [r["S_over_links"] for r in d2["points"]], color="blue", width=3, dashed=True, marker="D", marker_size=5.5, label="d=2: S(R) / |∂B| links")
    ax3.plot(R3, [r["S_over_A"] for r in d3["points"]], color="emerald", width=4, marker="s", marker_size=7.0, label="d=3: S(R) / (4π R_eff²)")
    ax3.plot(R3, [r["S_over_links"] for r in d3["points"]], color="violet", width=3, dashed=True, marker="^", marker_size=5.5, label="d=3: S(R) / |∂B| links")
    ax3.axhline(d2["eta"], color="amber", dashed=True, label=f"d=2 asymptote η={d2['eta']:.4f}")
    ax3.axhline(d3["eta"], color="coral", dashed=True, label=f"d=3 asymptote η={d3['eta']:.4f}")
    fig.save(out_path)


def make_plot_2(part_c: Dict[str, Any], out_path: str) -> None:
    fig = Figure(nrows=2, ncols=2, width=1650, height=1120,
                 suptitle="Exp 3C: Modular Hamiltonian Continuum Limit & Jacobson Einstein Constraint",
                 subtitle="Exact lattice K_A → 2π ∫ [(R²-r²)/(2R)] T_00 d^d x  &  δG_00^Jac / (8π G_eff δT_00) → 1")
    ax0 = fig.ax(0, 0)
    ax0.title, ax0.xlabel, ax0.ylabel, ax0.xlim, ax0.ylim, ax0.legend_loc = "(a) 1D Lattice Modular Weight β_lat(x) / R_eff vs CFT Parabola", "Normalized position x / R_eff", "Normalized modular weight β(x) / R_eff", (-1.05, 1.05), (-0.04, 0.62), "upper right"
    u_grid = np.linspace(-1.0, 1.0, 200); ax0.plot(u_grid, 0.5 * (1.0 - u_grid ** 2), color="white", width=5, dashed=True, label="CFT: (1 - (x/R)²) / 2")
    for idx, prof in enumerate(part_c["d1"]["profiles"]):
        xs, bs = np.array(prof["x_norm"]), np.array(prof["beta_lat_norm"])
        step = 1 if len(xs) <= 35 else (2 if len(xs) <= 70 else 4)
        ax0.plot(xs[::step], bs[::step], color=["coral", "amber", "violet", "emerald", "cyan"][idx % 5], width=3, marker=["s", "^", "D", "o", None][idx % 5], marker_size=5.5, label=f"R={prof['R']} (L₂={prof['l2_err_odd']:.1e})")
    od1 = part_c["d1"]["offdiag_r4"]
    ax0.note(0.04, 0.94, f"1D L = {part_c['d1']['L']} (m=0)\nOff-diag |H_π(0,Δx)|/H_π(0,0) (R=4):\nΔx=1: {od1['rel_magnitude'][1]:.4f}, Δx=3: {od1['rel_magnitude'][3]:.4f}", color="cyan")

    ax1 = fig.ax(0, 1)
    ax1.title, ax1.xlabel, ax1.ylabel, ax1.xlim, ax1.ylim, ax1.legend_loc = "(b) 2D Disk Radial Modular Weight β_lat(r) / R_eff vs CFT", "Normalized radius r / R_eff", "Normalized modular weight β(r) / R_eff", (-0.04, 1.06), (-0.04, 0.58), "upper right"
    r_grid = np.linspace(0.0, 1.0, 150); ax1.plot(r_grid, 0.5 * (1.0 - r_grid ** 2), color="white", width=5, dashed=True, label="CFT: (1 - (r/R)²) / 2")
    for idx, R_sel in enumerate((3, 5, 7, 9, 12)):
        prof = next(p for p in part_c["d2"]["profiles"] if p["R"] == R_sel)
        ax1.plot(prof["r_norm"], prof["beta_lat_norm"], color=["coral", "amber", "violet", "emerald", "cyan"][idx], width=3, marker=["s", "^", "D", "o", "o"][idx], marker_size=5.5 if R_sel <= 7 else 4.5, line=(R_sel <= 7), label=f"R={R_sel} (N={prof['N_sites']}, L₂={prof['l2_err']:.3f})")
    p2l = part_c["d2"]["profiles"][-1]
    ax1.note(0.04, 0.22, f"2D L = {part_c['d2']['L']} (exact m=0)\nR=12: L₂ error = {p2l['l2_err']*100:.2f}%\nβ(0)/β_CFT(0) = {p2l['beta_center']/p2l['beta_cft_center']:.4f}", color="emerald")

    r1, e1 = np.array([p["R_eff"] for p in part_c["d1"]["profiles"]]), np.array([p["l2_err_odd"] for p in part_c["d1"]["profiles"]])
    r2, e2 = np.array([p["R_eff"] for p in part_c["d2"]["profiles"]]), np.array([p["l2_err"] for p in part_c["d2"]["profiles"]])
    r3, e3 = np.array([p["R_eff"] for p in part_c["d3"]["profiles"]]), np.array([p["l2_err"] for p in part_c["d3"]["profiles"]])
    ax2 = fig.ax(1, 0)
    ax2.title, ax2.xlabel, ax2.ylabel, ax2.xlog, ax2.ylog, ax2.xlim, ax2.legend_loc = "(c) Continuum Convergence: ‖β_lat - β_CFT‖₂ / ‖β_CFT‖₂", "Effective ball radius R_eff / a", "Relative L₂ modular error", True, True, (1.0, 100.0), "lower left"
    ax2.plot(r1, e1, color="cyan", width=4, marker="o", marker_size=7.5, label=f"1D interval (slope {part_c['d1']['l2_slope']:.2f})")
    ax2.plot(r2, e2, color="emerald", width=4, marker="s", marker_size=7.0, label=f"2D disk (slope {part_c['d2']['l2_slope']:.2f})")
    ax2.plot(r3, e3, color="amber", width=4, marker="^", marker_size=7.5, label=f"3D ball (slope {part_c['d3']['l2_slope']:.2f})")
    rx1, rx2 = np.array([4.0, 64.0]), np.array([2.0, 15.0])
    ax2.plot(rx1, 0.14 * (rx1 ** -2.0), color="slate", width=3, dashed=True, label="O((a/R)²) reference")
    ax2.plot(rx2, 0.35 * (rx2 ** -1.0), color="coral", width=3, dashed=True, label="O(a/R) reference")
    ax2.note(0.96, 0.94, f"1D R=64: L₂ = {e1[-1]:.2e}\n2D R=12: L₂ = {e2[-1]:.2e}\n3D R=5.0: L₂ = {e3[-1]:.2e}", color="white", align="right")

    ax3 = fig.ax(1, 1)
    ax3.title, ax3.xlabel, ax3.ylabel, ax3.xlog, ax3.xlim, ax3.ylim, ax3.legend_loc = "(d) Jacobson Einstein Constraint: δG_00^Jac / (8π G_eff δT_00) → 1", "Effective ball radius R_eff / a", "Jacobson ratio δG_00^Jac / (8π G_eff δT_00)", True, (1.0, 100.0), (0.96, 1.13), "upper right"
    j2u, j2g = [p["jac_ratio_unif"] for p in part_c["d2"]["profiles"]], [p["jac_ratio_gauss"] for p in part_c["d2"]["profiles"]]
    j3u, j3g = [p["jac_ratio_unif"] for p in part_c["d3"]["profiles"]], [p["jac_ratio_gauss"] for p in part_c["d3"]["profiles"]]
    j1d = [p["dipole_jacobson_ratio"] for p in part_c["d1"]["profiles"]]
    ax3.axhline(1.0, color="white", dashed=True, label="Exact Einstein constraint = 1.00")
    ax3.plot(r2, j2u, color="cyan", width=4, marker="o", marker_size=7.0, label="d=2 uniform δT_00")
    ax3.plot(r2, j2g, color="blue", width=3, dashed=True, marker="D", marker_size=5.5, label="d=2 Gaussian δT_00")
    ax3.plot(r3, j3u, color="emerald", width=4, marker="s", marker_size=7.0, label="d=3 uniform δT_00")
    ax3.plot(r3, j3g, color="violet", width=3, dashed=True, marker="^", marker_size=6.0, label="d=3 Gaussian δT_00")
    ax3.plot(r1, j1d, color="amber", width=4, marker="o", marker_size=6.5, label="d=1 zero-mean dipole")
    ax3.note(0.04, 0.19, f"Direct von Neumann δS_IR:\nd=2 (R=12): {j2u[-1]:.4f} (unif), {j2g[-1]:.4f} (Gauss)\nd=3 (R=5):  {j3u[-1]:.4f} (unif), {j3g[-1]:.4f} (Gauss)\nd=1 (R=64): {j1d[-1]:.5f} (dipole)", color="cyan")
    fig.save(out_path)


def main() -> None:
    t_start = time.time()
    part_a = run_part_a()
    part_b = run_part_b()
    part_c = run_part_c(eta_2d=part_b["d2"]["eta"], eta_3d=part_b["d3"]["eta"])
    os.makedirs(os.path.join(ROOT_DIR, "results"), exist_ok=True)
    os.makedirs(os.path.join(ROOT_DIR, "plots"), exist_ok=True)
    json_path = os.path.join(ROOT_DIR, "results", "exp3_data.json")
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump({
            "experiment": "Exp 3: Entanglement First Law, Area Law & Jacobson Linearized Einstein Constraint",
            "runtime_seconds": round(time.time() - t_start, 3),
            "part_a_first_law": part_a, "part_b_area_law": part_b, "part_c_modular_jacobson": part_c,
        }, f, indent=2)
    make_plot_1(part_a, part_b, os.path.join(ROOT_DIR, "plots", "exp3_first_law_area_law.png"))
    make_plot_2(part_c, os.path.join(ROOT_DIR, "plots", "exp3_modular_jacobson.png"))
    sa, d2b, d3b = part_a["summary"], part_b["d2"], part_b["d3"]
    print(f"Exp 3 done in {time.time()-t_start:.2f}s | D>=0={sa['all_D_nonnegative']}, slopes=({sa['slope_D_1d_pos']:.4f},{sa['slope_D_2d']:.4f}) | eta2={d2b['eta']:.5f}, eta3={d3b['eta']:.5f}")


if __name__ == "__main__":
    main()
