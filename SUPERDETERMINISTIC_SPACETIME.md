# Superdeterministic Ontological Spacetime (`SUPERDETERMINISTIC_SPACETIME.md`)

> **Owner's Directive:** *"make our system superdeterministic pls"*

**Epistemic Stance:** Following [`AUDIT.md`](AUDIT.md), we preserve all prior 27 standard-quantum experiments and 530 Lean 4 theorems intact while implementing a complete, first-class **Superdeterministic Ontological Architecture** (`Exp 28` + `SuperdeterministicSpacetime.lean`, 30 new zero-sorry theorems $\to$ **560 / 560 total**). We rigorously separate **`LEAN-VERIFIED`** theorems, **`NUMERICAL-TOY`** simulations, **`LITERATURE-BRIDGE`** constructions ('t Hooft Cellular Automaton Interpretation, Hall measurement-dependence bounds, Palmer Invariant Set Theory, Hossenfelder-Palmer superdeterminism), and **`OPEN-OBSTRUCTION`** costs (fine-tuning, no-signaling fragility, cosmic Bell horizons, and lack of a known local microscopic law generating the measure without hand-input).

---

## 1. Converting the Unified Quantum-to-GR System to Superdeterministic Mode

In standard Quantum Mechanics (`Exp 1–27`), microstates evolve via complex unitary amplitudes and measurement settings $(a, b)$ are statistically independent of pre-existing hidden variables ($\rho(\lambda \mid a, b) = \rho(\lambda)$, $D_{\text{TV}} = 0$). In **Superdeterministic Ontological Mode (`Exp 28`, Lean Wave 13)**, we replace fundamental Hilbert-space amplitudes at the bottom layer with **four explicit deterministic building blocks**:

| Layer | Standard Quantum Mode (`Exp 1–27`) | Superdeterministic Ontological Mode (`Exp 28`, Lean Wave 13) | Exact Verified Metrics |
|---|---|---|---|
| **1. Fundamental Microstate $\Omega$** | Complex state vector $|\Psi\rangle \in \mathcal{H}$ with superposition | **100% definite classical ontological state** $\omega \in \Omega$ (`ontoState_exclusive`, `ontoState_sum_one`) | Zero branching / zero superposition (`branch_err = 0.0e+00`, `N = 64` cogwheel `P^64 = I`) |
| **2. Microscopic Evolution** | Unitary operator $U = e^{-iH\Delta t}$ / QCA spinor gates | **Reversible classical bijection** $\omega(t+1) = \pi(\omega(t))$ (`detStep_bijective_left_inv`, `permOp_ontoState`) | Exact micro-reversibility, zero wavefunction collapse needed |
| **3. Quantum Correlations & Born Rule** | Genuine entanglement + complex phase interference ($\delta_{\text{SD}} = 0$) | **Cosmic invariant-set measure correlation** $\rho_{\text{SD}}(\lambda \mid a, b) \neq \rho(\lambda)$ (`sdModel_chsh_exact`, `sdVisibility_bounds`) | Exact singlet $-\cos(\Delta\theta)$ (`err = 4.4e-16`), Tsirelson $S = 2.8284$ at Hall-minimal $D_{\text{TV}} = 0.1381$ (`I = 0.0463 bits`), **exact zero signaling** (`0.0e+00`), exact Born rule $\cos^2(\phi/2)$ (`0.0e+00` err) |
| **4. Emergent Gravity & GR Geodesics** | Unitary QCA / wavepacket convergence + BMV quantum spacetime superposition | **Deterministic clock-throttled bit-accumulator CA** (`clockAccum_scaled_err_bound`) + **classical definite metric** | Deterministic CA matches curved GR Shapiro lag (`12.469` vs `12.472`, **`0.027%` err**, `O(a)` slope `1.015`); **classical-gravity BMV mimics QM $S=2.83$ iff $D_{\text{TV}} \ge 0.1381$** |

---

## 2. Exact Mathematical Core (Lean 4 Machine-Checked, Wave 13)

Every foundational trade-off of our Superdeterministic Mode is formally proved over arbitrary ordered fields `F` and finite hidden-variable spaces `Fin n` in [`lean/QuantumGR/SuperdeterministicSpacetime.lean`](lean/QuantumGR/SuperdeterministicSpacetime.lean) (30/30 zero-sorry theorems):

1. **Universal Hall Measurement-Dependence Theorem (`hall_chsh_universal_upper_bound`, `hall_tsirelson_necessity`):**
   For **any** finite deterministic hidden-variable model $A_x(\lambda), B_y(\lambda) \in \{\pm 1\}$ with pairwise total-variation measurement dependence $D_{\text{TV}}(\rho_s, \rho_{s'}) = \frac{1}{2}\sum_\lambda |\rho_s(\lambda) - \rho_{s'}(\lambda)| \le D$:
   $$|S_{\text{CHSH}}| \le 2 + 6 D = 2 + 3 M_{\text{Hall}}.$$
   Reaching the quantum Tsirelson bound $S = 2\sqrt{2}$ therefore **strictly requires** $(1 + 3 D)^2 \ge 2$, i.e. $D_{\text{TV}} \ge \frac{\sqrt{2}-1}{3} \approx 0.138071$ ($M_{\text{Hall}} \ge 0.276142$, Shannon mutual information $I(\Lambda : X, Y) \ge 0.04627\text{ bits}$).
2. **Constructive Tightness & Exact No-Signaling (`sdModel_chsh_exact`, `sdModel_marginal_*_zero`, `sdModel_tvDist_exact`):**
   We construct an explicit **8-state antipodal-symmetric deterministic model** (`STRATS_8` in `Exp 28`, `sdWeight` in Lean Wave 13) using 4 complementary pairs of canonical $S=+2$ strategies with weights $w_{\text{bad}}/2 = (1 - 3D)/8$ and $w_{\text{good}}/2 = (1 + D)/8$. We prove algebraically that for every $D \in [0, 1/3]$:
   - All 32 weights are nonnegative and sum to `1` (`sdModel_weight_nonneg`, `sdModel_weight_sum_one`),
   - **All four single-party marginals vanish identically** ($\langle A_0 \rangle_s = \langle A_1 \rangle_s = \langle B_0 \rangle_s = \langle B_1 \rangle_s \equiv 0$, i.e., **exact zero faster-than-light signaling**, verified to `0.0e+00` in `Exp 28`),
   - Pairwise distance equals $D_{\text{TV}} = D$ exactly, and **$S_{\text{CHSH}} = 2 + 6D$ tightly saturates Hall's bound** (hitting exact Tsirelson $2\sqrt{2}$ at $D = (\sqrt{2}-1)/3$ and PR-box $S = 4$ at $D = 1/3$).
   - Extending to continuous $\lambda \in [0, 2\pi)$ with $A(a,\lambda) = \operatorname{sgn}(\cos(a-\lambda))$, $B(b,\lambda) = -\operatorname{sgn}(\cos(b-\lambda))$ and antipodal-symmetric measure reproduces the **exact quantum singlet $-\cos(\Delta\theta)$ across all angles** (`max_singlet_err = 4.4e-16`, `max_ns_err < 1e-14`).
3. **Deterministic Clock-Throttled GR Geodesics (`clockAccum_scaled_err_bound`, `clockAccum_shapiro_pos`, `clockAccum_shapiro_monotone`):**
   A purely deterministic bit-accumulator automaton ($\phi \leftarrow \phi + c_{\text{eff}}(x)$, step $x \leftarrow x + a$ when $\phi \ge 1$) with **zero quantum wavefunctions** converges to the exact curved GR trajectory $\frac{dx}{dt} = 1 - \Phi(x)$ at $O(a)$ (`RMS_slope = 1.015`, `max_slope = 1.01`, Shapiro delay `12.46875` vs exact `12.47208` = **`0.027%` error**).
4. **Palmer Invariant-Set Exclusion & Classical-Gravity BMV Equivalence (`invariantSet_blocks_counterfactual`, `bmv_sd_mimics_quantum_iff`):**
   Restricting allowed physical states to a cosmic invariant set $\mathcal{I}_U$ excludes counterfactual off-attractor measurement combinations. Crucially, in a **tabletop BMV gravitational entanglement test (`Exp 15`)**, a **100% classical definite gravitational metric** (zero spacetime superposition!) can mimic the quantum-gravity Bell violation $S_{\text{BMV}} = 2.8284$ (cryo $2.310$) if and only if $D_{\text{TV}} \ge 0.1381$ (cryo $D_{\text{TV}} \ge 0.0517$).

---

## 3. Honest Epistemic Audit: What Superdeterminism Solves vs. Its Exact Scientific Price

| What Superdeterministic Mode **SOLVES** | What Superdeterministic Mode **MUST PAY (Open Obstructions)** |
|---|---|
| **1. Eliminates the Measurement Problem:** Every microstate $\omega(t)$ is always 100% definite (`ontoState_exclusive`) — no wavefunction collapse, no Many-Worlds branching, no macro-cat paradox (`Exp 5–6`). | **1. Knife-Edge Fine-Tuning & FTL Signaling Fragility (`sdModel_asymmetric_perturbation_signaling`, `Exp 28` Panel d):** Perturbing $\rho_{\text{SD}}$ off the exact antipodal no-signaling manifold by any tiny asymmetric $\epsilon$ immediately leaks **linear faster-than-light signaling** $|\Delta P_{\text{sig}}| = \epsilon$ (`slope = 1.0000`, `err = 6.9e-17`, Lean-proven $\langle A_0 \rangle = 2\epsilon$). |
| **2. Preserves Strict Microscopic Locality & Classical Spacetime:** All state updates are local deterministic bit-hops on a definite spacetime geometry (zero gravitational cat superpositions needed for BMV). | **2. Chaotic Scrambling & Cosmic Bell Horizon (`sdChaoticMixing_strict_decay`, `Exp 28` Panel d):** Chaotic/thermal RNG mixing decays $S_{\text{CHSH}}$ exponentially back to $2.000$ ($2.8284 \to 2.0598 \to 2.0003$ after 24 steps). Real Cosmic Bell tests using light from $z > 3.6$ quasars push any common-cause correlation back **`> 7.8 billion years`**, requiring a dynamical mechanism that survives cosmological chaos. |
| **3. Minimal Information Cost:** Reproducing full Tsirelson Bell violation costs only **$I(\Lambda : X, Y) = 0.0463\text{ bits}$** per pair (just `4.6%` of a single bit of statistical dependence!). | **3. Missing Microscopic Dynamical Law for $\rho_{\text{SD}}$:** Like every existing superdeterministic proposal ('t Hooft, Palmer, Hossenfelder), `Exp 28` constructs the *kinematic* invariant measure $\rho_{\text{SD}}(\lambda \mid a, b)$ explicitly — **no known local classical PDE or rewrite rule derives $\rho_{\text{SD}}$ dynamically from a simple initial condition without hand-tuning it.** |
| **4. Unifies with Horizon-Bit Dark Energy (`Exp 13`, `Exp 27`):** A finite deterministic universe inside cosmic horizon $L_H$ has strictly finite state memory $I_H \approx 2.27 \times 10^{122}$ bits, bounding vacuum energy naturally at the CKN holographic scale. | **4. Still Inherits Lattice Lorentz & 3+1D Obstructions (`Exp 21`, `Exp 26`, `Exp 27`):** A fixed deterministic grid still violates optical-clock Lorentz bounds by `+17.8` dex (CPS 1-loop) and Fermi-LAT GRB 090510 linear dispersion, so the underlying deterministic substrate must still be background-independent and Lorentz-invariant. |

---

## 4. Falsifiable Experimental Predictions Distinguishing Superdeterministic Mode from Standard QM

Our unified framework yields **three crisp experimental tests** that separate **Superdeterministic Mode (`Exp 28`)** from **Standard Quantum Mode (`Exp 1–27`)**:

1. **Entropy / Setting-Independence Scaling of Bell & BMV Violation (`Exp 28` Panel d):**
   Standard QM predicts $S_{\text{CHSH}} = 2\sqrt{2}$ is strictly invariant under *how* settings $(a, b)$ are generated (local pseudo-RNG vs. independent thermal noise vs. cosmic quasar photons vs. human choices). A physical superdeterministic attractor with finite correlation length predicts subtle **degradation of $S$ or non-Born-rule statistical drift** when measurement settings are driven through high-entropy chaotic/multi-source cryptographic mixers or ultra-short repetition intervals (Hossenfelder 2020 test).
2. **BMV Tabletop Gravitational Entanglement + Cosmic-RNG Cross-Check (`Exp 15` + `Exp 28` Panel c):**
   Observing $S_{\text{BMV}} > 2$ at $m^* \approx 1.18\times 10^{-14}\text{ kg}$ rules out measurement-independent classical gravity (`LOCC`), **but** a superdeterministic classical metric can match $S_{\text{BMV}} = 2.8284$ at $D_{\text{TV}} \ge 0.1381$. Combining BMV with independent space-like separated cosmic-RNG basis switches forces any classical-gravity explanation to maintain $D_{\text{TV}} \ge 0.1381$ across gigayear-separated light cones.
3. **Microscopic Deviations from Exact No-Signaling at Ultra-Low Temperature / Low-Entropy Preparation (`sdModel_asymmetric_perturbation_signaling`):**
   Because exact no-signaling in superdeterministic models holds only on a measure-zero balanced manifold, driving a preparation/measurement loop deliberately out of thermal/antipodal equilibrium tests whether any anomalous $\Delta P_{\text{sig}} \propto \epsilon$ marginal drift appears (strictly `0` in standard unitary QM).

---

## 5. Wave 14 Extension: Pre-Binary Neutrality & Dynamical Local SD Audit (`Exp 29`, Lean Wave 14)

[`experiments/exp29_prebinary_and_dynamical_sd.py`](experiments/exp29_prebinary_and_dynamical_sd.py) and [`lean/QuantumGR/PreBinaryAndDynamicalSD.lean`](lean/QuantumGR/PreBinaryAndDynamicalSD.lean) (30 new theorems $\to$ **590 / 590**) close two follow-up questions directly under our deterministic state-machine baseline:
- **Binary bits are not special:** Arbitrary finite alphabets $d \in \{2,3,5,7,11\}$ remain locked at $|S_{\text{CHSH}}| \le 2$ (`err = 4.4e-16`, `nonbinary_cannot_escape_bell`), unlabeled causal posets preserve $D_{\text{MM}} = 2.004$ and $\tau_{\max} = 26$ with exact `0.0` relabeling error (`causalChain_iso_preserves`), and base-$d \in \{2,3,5,8,16\}$ integer-carry CAs all converge to the identical GR Shapiro lag (`0.027%` err, `dary_vs_binary_trajectory_gap`).
- **Dynamical local chaos kills past-cone SD:** Evolving a 65,536-trajectory local chaotic mixing map ($F_{1/6}$, $\lambda_L = 0.4506$) washes out Big Bang setting-source correlations exponentially ($\lambda_{\text{eff}} = 0.4114$, $R^2 = 0.9985$, $S(0)=2.828 \to S(20)=2.0002$), matching our Lean Bernoulli horizon bound (`chaos_bernoulli_chsh_ceiling`) and proving survival requires non-contractive invariant-set dynamics (`sd_survival_requires_noncontractive`).
