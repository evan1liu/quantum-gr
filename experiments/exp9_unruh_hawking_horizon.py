"""Exp 9: Bisognano-Wichmann Unruh Temperature & Unitary Hawking-to-Classical-GR Black Hole Limit."""

from __future__ import annotations

import json
import math
import os
import sys
import time
from typing import Dict, List

import numpy as np
from scipy.linalg import expm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from darkplot import Figure

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLOTS_DIR = os.path.join(REPO_ROOT, "plots")
RESULTS_DIR = os.path.join(REPO_ROOT, "results")


def run_part_a_unruh_bisognano_wichmann() -> Dict:
    """Exact 1D free-fermion Eisler-Peschel modular weight beta(x) + 3+1D Unruh-DeWitt KMS detailed balance."""
    R_list = [8, 12, 16, 20]
    mid_errs: List[float] = []
    profile_20: Dict = {}
    for R in R_list:
        idx = np.arange(R)
        diff = idx[:, None] - idx[None, :]
        denom = np.where(diff == 0, 1.0, diff)
        C = np.where(diff == 0, 0.5, np.sin(0.5 * math.pi * diff) / (math.pi * denom))
        evals, V = np.linalg.eigh(C)
        ec = np.clip(evals, 1e-15, 1.0 - 1e-15)
        eps = np.log((1.0 - ec) / ec)
        H_ent = (V * eps[None, :]) @ V.T
        x_bond = np.arange(1, R, dtype=float)
        beta_eff = np.zeros(R - 1, dtype=float)
        for i in range(R - 1):
            val = 0.0
            for r in range(R):
                a_i, b_i = i - r, i + 1 + r
                if a_i < 0 or b_i >= R:
                    break
                val += -2.0 * ((-1) ** r) * (2 * r + 1) * H_ent[a_i, b_i]
            beta_eff[i] = val
        cft = 2.0 * math.pi * x_bond * (1.0 - x_bond / R)
        mid = R // 2 - 1
        rel_mid = abs(float(beta_eff[mid] - cft[mid])) / float(cft[mid])
        mid_errs.append(rel_mid)
        if R == 20:
            profile_20 = {
                "x": x_bond.tolist(),
                "beta_lat": beta_eff.tolist(),
                "beta_cft": cft.tolist(),
                "beta_rindler": (2.0 * math.pi * x_bond).tolist(),
                "mid_rel_err": rel_mid,
            }
    bw_conv_slope = float(np.polyfit(np.log(R_list), np.log(mid_errs), 1)[0])

    # Exact real-axis 3+1D Unruh-DeWitt detector KMS detailed balance (inertial-subtracted smooth quadrature)
    a_list = [0.4, 0.8, 1.6, 3.2]
    Omega = 1.0
    udw_rows = []
    k_grid = np.linspace(0.0, 22.0, 22001)
    dk = k_grid[1] - k_grid[0]
    for a in a_list:
        T_sw = 25.0 / a
        t_r = np.linspace(-8.0 * T_sw, 8.0 * T_sw, 16001)
        dt_r = t_r[1] - t_r[0]
        at2 = 0.5 * a * t_r
        safe_at2 = np.where(np.abs(at2) < 1e-4, 1.0, at2)
        safe_t = np.where(np.abs(at2) < 1e-4, 1.0, t_r)
        dG = np.where(
            np.abs(at2) < 1e-4,
            (a * a) / (48.0 * math.pi * math.pi) * (1.0 - at2 * at2 / 15.0),
            -(1.0 / (4.0 * math.pi * math.pi)) * ((0.5 * a / np.sinh(safe_at2)) ** 2 - 1.0 / (safe_t * safe_t)),
        )
        W_r = np.exp(-(t_r * t_r) / (2.0 * T_sw * T_sw))
        dF = float(np.sum(W_r * np.cos(Omega * t_r) * dG) * dt_r)
        F0_p = float(np.sum(k_grid * math.sqrt(2.0 * math.pi) * T_sw * np.exp(-0.5 * (T_sw * (k_grid + Omega)) ** 2)) * dk / (4.0 * math.pi ** 2))
        F0_m = float(np.sum(k_grid * math.sqrt(2.0 * math.pi) * T_sw * np.exp(-0.5 * (T_sw * (k_grid - Omega)) ** 2)) * dk / (4.0 * math.pi ** 2))
        Fp, Fm = F0_p + dF, F0_m + dF
        T_meas = Omega / math.log(Fm / Fp)
        T_ex = a / (2.0 * math.pi)
        udw_rows.append({"a": a, "T_U_meas": T_meas, "T_U_exact": T_ex, "rel_err": abs(T_meas - T_ex) / T_ex})
    udw_slope = float(np.polyfit(np.log(a_list), np.log([r["T_U_meas"] for r in udw_rows]), 1)[0])
    return {
        "R_list": R_list,
        "bw_mid_rel_errs": mid_errs,
        "bw_conv_slope": bw_conv_slope,
        "profile_R20": profile_20,
        "udw_kms": udw_rows,
        "udw_slope_vs_a": udw_slope,
    }


def run_part_b_lattice_pg_horizon() -> Dict:
    """Real-time unitary symplectic single-BH Painleve-Gullstrand lattice (open BC: zero white-hole laser!)."""
    N, m = 220, 1e-4
    x = np.arange(N, dtype=float)
    K = np.zeros((N, N))
    D = np.zeros((N, N))
    for i in range(N):
        K[i, i] = 2.0 + m * m
        if i + 1 < N:
            K[i, i + 1], D[i, i + 1] = -1.0, 0.5
        if i - 1 >= 0:
            K[i, i - 1], D[i, i - 1] = -1.0, -0.5
    w2, V = np.linalg.eigh(K)
    w_eig = np.sqrt(w2)
    X0 = (V * (0.5 / w_eig)[None, :]) @ V.T
    P0 = (V * (0.5 * w_eig)[None, :]) @ V.T
    Gamma0 = np.block([[X0, np.zeros((N, N))], [np.zeros((N, N)), P0]])
    G_R0 = 0.5 * (P0 + D @ X0 @ D.T)
    Omega_symp = np.block([[np.zeros((N, N)), np.eye(N)], [-np.eye(N), np.zeros((N, N))]])

    v_int, x_bh, T_hold = 1.6, 100.0, 48.0  # Fluid velocity u = -v = -1.6 inside (x < 100), 0 outside => single BH horizon!
    ext_s, ext_n = 108, 36
    x_w = np.arange(ext_n, dtype=float)
    hann = np.sin(math.pi * (x_w + 0.5) / ext_n) ** 2
    hann /= math.sqrt(np.sum(hann * hann))
    k_probes = np.linspace(0.18, 0.56, 11)

    sigs = [1.4, 2.0, 2.8]
    pg_runs = []
    ridge_map = None
    ridge_ray_err = 0.0
    for sig_h in sigs:
        v_full = v_int * 0.5 * (1.0 - np.tanh((x - x_bh) / sig_h))
        xf = np.linspace(80.0, 120.0, 4001)
        vf = v_int * 0.5 * (1.0 - np.tanh((xf - x_bh) / sig_h))
        ih = int(np.argmin(np.abs(vf - 1.0)))
        x_h_exact = float(xf[ih])
        kappa = abs(float((vf[ih + 1] - vf[ih - 1]) / (xf[ih + 1] - xf[ih - 1])))
        T_ex = kappa / (2.0 * math.pi)

        A = 0.5 * (v_full[:, None] * D + D * v_full[None, :])
        M_gen = np.zeros((2 * N, 2 * N))
        M_gen[:N, :N], M_gen[:N, N:] = A, np.eye(N)
        M_gen[N:, :N], M_gen[N:, N:] = -K, -A.T
        S = expm(M_gen * T_hold)
        symp_err = float(np.max(np.abs(S.T @ Omega_symp @ S - Omega_symp)))

        Gt = S @ Gamma0 @ S.T
        Xt, Ct, Pt = Gt[:N, :N], Gt[:N, N:], Gt[N:, N:]
        G_Rt = 0.5 * (Pt + D @ Xt @ D.T - D @ Ct - Ct.T @ D.T)
        dGR = G_Rt - G_R0
        dGR_w = dGR[ext_s : ext_s + ext_n, ext_s : ext_s + ext_n]

        ws, ns = [], []
        for kp in k_probes:
            w = math.sqrt(4.0 * math.sin(0.5 * kp) ** 2 + m * m)
            f = hann * np.exp(-1j * kp * x_w)
            norm_R = ((w + math.sin(kp)) ** 2) / (4.0 * w)
            nk = float(np.vdot(f, dGR_w @ f).real) / norm_R
            ws.append(w)
            ns.append(max(nk, 1e-12))
        wa, na = np.array(ws), np.array(ns)
        fmask = (wa >= 0.18) & (wa <= 0.48) & (na > 5e-4)
        y_pl = np.log(1.0 + 1.0 / na[fmask])
        T_fit = float(np.dot(wa[fmask], wa[fmask]) / np.dot(wa[fmask], y_pl))
        pg_runs.append({
            "sigma_h": sig_h,
            "x_h": x_h_exact,
            "kappa": kappa,
            "M_equiv": 1.0 / (4.0 * kappa),
            "T_H_exact": T_ex,
            "T_H_fit": T_fit,
            "T_rel_err": abs(T_fit - T_ex) / T_ex,
            "symplectic_err": symp_err,
            "omegas": ws,
            "n_R": ns,
        })
        if abs(sig_h - 2.0) < 1e-9:
            def sm(mat: np.ndarray) -> np.ndarray:
                b = 0.25 * mat[:-2, :] + 0.5 * mat[1:-1, :] + 0.25 * mat[2:, :]
                return 0.25 * b[:, :-2] + 0.5 * b[:, 1:-1] + 0.25 * b[:, 2:]
            # Cross-horizon Hawking-partner block: x_in in [72..97] (interior) vs x_out in [102..135] (exterior)
            blk = sm(sm(dGR[70:100, 100:138]))
            ridge_map = blk.tolist()
            # Measure RMS deviation of negative correlation ridge peak from exact partner ray x_in = x_h - 0.6*(x_out - x_h)
            errs = []
            for j in range(4, 28, 2):
                x_out = 102.0 + j
                x_in_pred = x_h_exact - 0.6 * (x_out - x_h_exact)
                x_in_peak = 72.0 + float(np.argmin(blk[:, j]))
                errs.append(abs(x_in_peak - x_in_pred))
            ridge_ray_err = float(np.mean(errs))
    return {"N": N, "T_hold": T_hold, "v_int": v_int, "runs": pg_runs, "ridge_map_sig2": ridge_map, "ridge_ray_mae_sites": ridge_ray_err}


def run_part_c_hawking_macro_limit() -> Dict:
    """Exact unitary Hawking (1975) collapsing-horizon wavepacket Bogoliubov transform across M/M_P in [1, 100]."""
    nu = np.linspace(-2.5, 2.5, 501)
    dnu = nu[1] - nu[0]
    eps = 0.001
    s1 = np.linspace(-40.0, 0.0, 2001)
    ds1 = s1[1] - s1[0]
    t1 = np.exp(s1)
    t2 = np.linspace(1.0, 6000.0, 120001)
    dt2 = t2[1] - t2[0]
    w1 = np.ones_like(s1) * ds1
    w1[0] *= 0.5
    w1[-1] *= 0.5
    w2 = np.ones_like(t2) * dt2
    w2[0] *= 0.5
    w2[-1] *= 0.5
    wt1_a, wt1_b = w1 * t1 * np.exp(-(eps + 1j) * t1), w1 * t1 * np.exp(-(eps - 1j) * t1)
    wt2_a, wt2_b = w2 * np.exp(-(eps + 1j) * t2), w2 * np.exp(-(eps - 1j) * t2)
    lt2 = np.log(t2)
    M_a = np.array([np.sum(np.exp(-1j * nv * s1) * wt1_a) + np.sum(np.exp(-1j * nv * lt2) * wt2_a) for nv in nu])
    M_b = np.array([np.sum(np.exp(-1j * nv * s1) * wt1_b) + np.sum(np.exp(-1j * nv * lt2) * wt2_b) for nv in nu])

    sz = 20.0
    M_list = [1.0, 2.0, 4.0, 10.0, 25.0, 60.0, 100.0]
    rows = []
    for M in M_list:
        kappa = 1.0 / (4.0 * M)
        T_ex = kappa / (2.0 * math.pi)
        w_grid = np.linspace(0.25 * T_ex, 8.5 * T_ex, 24)
        ns, uerrs = [], []
        for w in w_grid:
            om = w / kappa
            Fpsi2 = math.sqrt(8.0 * math.pi * sz * sz) * np.exp(-2.0 * sz * sz * (nu + om) ** 2) / (2.0 * om)
            al2 = float(np.sum((np.abs(M_a) ** 2 / math.pi) * Fpsi2) * dnu / (2.0 * math.pi))
            be2 = float(np.sum((np.abs(M_b) ** 2 / math.pi) * Fpsi2) * dnu / (2.0 * math.pi))
            ns.append(be2)
            uerrs.append(abs((al2 - be2) - 1.0))
        na = np.array(ns)
        fmask = (w_grid >= 0.6 * T_ex) & (w_grid <= 5.5 * T_ex)
        y_pl = np.log(1.0 + 1.0 / na[fmask])
        T_fit = float(np.dot(w_grid[fmask], w_grid[fmask]) / np.dot(w_grid[fmask], y_pl))
        flux = float(np.trapz(w_grid * na, w_grid) / (2.0 * math.pi))
        flux_ex = (math.pi / 12.0) * (T_ex ** 2)
        rows.append({
            "M": M,
            "kappa": kappa,
            "T_H_exact": T_ex,
            "T_H_fit": T_fit,
            "T_rel_err": abs(T_fit - T_ex) / T_ex,
            "flux_num": flux,
            "flux_exact": flux_ex,
            "flux_rel_err": abs(flux - flux_ex) / flux_ex,
            "max_unitarity_err": max(uerrs),
        })
    sl_T = float(np.polyfit(np.log(M_list), np.log([r["T_H_fit"] for r in rows]), 1)[0])
    sl_F = float(np.polyfit(np.log(M_list), np.log([r["flux_num"] for r in rows]), 1)[0])
    return {"M_sweep": rows, "slope_T_vs_M": sl_T, "slope_Flux_vs_M": sl_F}


def run_exp9() -> Dict:
    t0 = time.time()
    os.makedirs(PLOTS_DIR, exist_ok=True)
    os.makedirs(RESULTS_DIR, exist_ok=True)

    pa = run_part_a_unruh_bisognano_wichmann()
    pb = run_part_b_lattice_pg_horizon()
    pc = run_part_c_hawking_macro_limit()
    elapsed = time.time() - t0
    data = {"part_a_unruh_bw": pa, "part_b_lattice_pg": pb, "part_c_hawking_macro": pc, "runtime_sec": elapsed}

    out_json = os.path.join(RESULTS_DIR, "exp9_data.json")
    with open(out_json, "w") as f:
        json.dump(data, f, separators=(",", ":"))

    fig = Figure(
        2, 2, width=1560, height=1080,
        suptitle="Exp 9: Unruh Rindler Modular Horizon & Unitary Hawking-to-GR Black Hole Limit",
        subtitle="Exact Lattice Bisognano-Wichmann & Unruh-DeWitt KMS (Top-Left) | Symplectic PG Lattice & Hawking Macroscopic Limit",
    )

    # Panel (0,0): Eisler-Peschel Bisognano-Wichmann modular weight + Unruh-DeWitt KMS badge
    ax00 = fig.ax(0, 0)
    ax00.title = "Bisognano-Wichmann β(x) (R=20) & Unruh-DeWitt KMS"
    ax00.xlabel = "Bond Distance x from Rindler Horizon (R = 20)"
    ax00.ylabel = "Local Modular Inverse Temp β(x)"
    pr = pa["profile_R20"]
    ax00.plot(pr["x"], pr["beta_cft"], color="amber", dashed=True, width=3, label="Exact CFT β = 2πx(1 - x/R)")
    ax00.plot(pr["x"], pr["beta_lat"], color="cyan", marker="o", marker_size=5, label="Exact Lattice Dirac Modular β(x)")
    ax00.plot(pr["x"][:5], pr["beta_rindler"][:5], color="slate", dashed=True, width=2, label="Rindler Tangent 2πx (T_U=a/2π)")
    ax00.legend_loc = "lower center"
    max_udw_err = max(r["rel_err"] for r in pa["udw_kms"])
    ax00.note(
        0.04, 0.80,
        f"Midpoint err: {pr['mid_rel_err']:.2e}\nO(R^{pa['bw_conv_slope']:.2f}) conv!\n3+1D UDW KMS:\nT_U ~ a^{pa['udw_slope_vs_a']:.4f}\nmax err {max_udw_err*100:.2f}%",
        color="emerald",
    )

    # Panel (0,1): Clean Cross-Horizon Hawking-Partner Entanglement Moustache (Single BH, Open BC)
    ax01 = fig.ax(0, 1)
    ax01.title = "Cross-Horizon Hawking-Partner Ridge Δ⟨J_R(x_in)J_R(x_out)⟩"
    ax01.xlabel = "Exterior Hawking Quantum Site x_out (> x_BH)"
    ax01.ylabel = "Interior Partner Site x_in (< x_BH)"
    rmap = np.array(pb["ridge_map_sig2"])
    vmax = float(np.max(np.abs(rmap)))
    ax01.imshow(rmap, cmap="coolwarm", vmin=-vmax, vmax=vmax, cbar_label="Δ⟨J_R J_R⟩", extent=(102, 135, 72, 97))
    x_h2 = pb["runs"][1]["x_h"]
    xo_line = np.linspace(102.0, 135.0, 50)
    xi_line = x_h2 - 0.6 * (xo_line - x_h2)
    ax01.plot(xo_line, xi_line, color="amber", dashed=True, width=2, label="Exact Ray x_in=x_h-0.6(x_out-x_h)")
    ax01.legend_loc = "lower left"
    ax01.note(0.56, 0.80, f"Peak vs exact ray:\nMAE = {pb['ridge_ray_mae_sites']:.2f} sites!\nZero white-hole laser", color="amber")

    # Panel (1,0): IR-Safe Chiral Outgoing Lattice Hawking Spectrum
    ax10 = fig.ax(1, 0)
    ax10.title = "Unitary Lattice Chiral Hawking Spectrum: ln(1 + 1/n_R(ω))"
    ax10.xlabel = "Outgoing Frequency ω"
    ax10.ylabel = "ln(1 + 1 / n_R(ω))   [Planck = ω / T_H]"
    cols = ["coral", "cyan", "emerald"]
    for idx_r, r in enumerate(pb["runs"]):
        wa, na = np.array(r["omegas"]), np.array(r["n_R"])
        pm = (wa >= 0.16) & (wa <= 0.50) & (na > 5e-4)
        ax10.plot(wa[pm], np.log(1.0 + 1.0 / na[pm]), color=cols[idx_r], marker="o",
                  label=f"σ={r['sigma_h']}: T={r['T_H_fit']:.4f} (ex {r['T_H_exact']:.4f})")
        ax10.plot(wa[pm], wa[pm] / r["T_H_exact"], color=cols[idx_r], dashed=True, width=2)
    ax10.legend_loc = "upper left"
    r20 = pb["runs"][1]
    ax10.note(
        0.52, 0.16,
        f"σ=2.0: T_fit={r20['T_H_fit']:.4f}\nExact κ/2π={r20['T_H_exact']:.4f}\nError = {r20['T_rel_err']*100:.2f}%\n||SᵀΩS-Ω||={r20['symplectic_err']:.1e}",
        color="cyan",
    )

    # Panel (1,1): Macroscopic Classical GR BH Limit (M/M_P -> inf)
    ax11 = fig.ax(1, 1)
    ax11.title = "Macroscopic BH Limit (M/M_P → ∞): Quantum → Classical GR"
    ax11.xlabel = "Black Hole Mass M / M_P  (= 1 / 4Gκ)"
    ax11.ylabel = "Hawking Temp T_H & Flux L_H"
    ax11.xlog = True
    ax11.ylog = True
    ms = [r["M"] for r in pc["M_sweep"]]
    Ts = [r["T_H_fit"] for r in pc["M_sweep"]]
    Tex = [r["T_H_exact"] for r in pc["M_sweep"]]
    Fs = [r["flux_num"] for r in pc["M_sweep"]]
    Fex = [r["flux_exact"] for r in pc["M_sweep"]]
    ax11.plot(ms, Tex, color="slate", dashed=True, width=2, label="Exact T_H = 1/(8πGM) ∝ M⁻¹")
    ax11.plot(ms, Ts, color="cyan", marker="o", label=f"Unitary Bogoliubov T_H (slope {pc['slope_T_vs_M']:.3f})")
    ax11.plot(ms, Fex, color="slate", dashed=True, width=2)
    ax11.plot(ms, Fs, color="coral", marker="s", label=f"Hawking Flux L_H (slope {pc['slope_Flux_vs_M']:.3f})")
    pg_m = [r["M_equiv"] for r in pb["runs"]]
    pg_t = [r["T_H_fit"] for r in pb["runs"]]
    ax11.plot(pg_m, pg_t, color="amber", marker="D", width=0, marker_size=6, label="Real-Time PG Lattice T_H")
    ax11.legend_loc = "lower left"
    max_u = max(r["max_unitarity_err"] for r in pc["M_sweep"])
    ax11.note(
        0.54, 0.72,
        f"T_H err: {pc['M_sweep'][0]['T_rel_err']*100:.2f}%\n|α|²-|β|²=1 ± {max_u:.1e}\nM→∞: T_H, L_H → 0\n(Eternal GR BH!)",
        color="amber",
    )

    out_png = os.path.join(PLOTS_DIR, "exp9_unruh_hawking_horizon.png")
    fig.save(out_png)
    print(
        f"Exp 9 done in {elapsed:.2f}s | BW R=20 err={pr['mid_rel_err']:.2e} (slope {pa['bw_conv_slope']:.2f}) | "
        f"UDW max_err={max_udw_err:.2e} | PG sig=2.0 T_err={r20['T_rel_err']*100:.2f}% | "
        f"Macro T_slope={pc['slope_T_vs_M']:.4f}, F_slope={pc['slope_Flux_vs_M']:.4f}, T_err={pc['M_sweep'][0]['T_rel_err']:.2e}"
    )
    return data


if __name__ == "__main__":
    run_exp9()
