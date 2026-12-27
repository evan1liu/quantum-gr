# Quantum-GR: Emergent Spacetime, Quantum Physics, Gravity & Dark Sector from Discrete State-Update Rules

An intensive theoretical, computational, and machine-checked formal verification study built on a discrete information and state-update foundation of physics:

> **Core Thesis (State-Machine / Information-Update Foundation):** *At the most fundamental level, there is no pre-existing space, time, or Hilbert-space wavefunction — only information/data, discrete states (not restricted to binary bits), and local state-updating rules $s(t+1) = F(s(t))$. Space, time, quantum mechanics, General Relativity, black-hole bounds, dark matter, and dark energy are investigated as emergent regimes of that underlying update system — including testing where Einstein's GR converges vs. where it can fail in UV and IR/dark-sector regimes.*
>
> **Thesis Evolution:** Waves 1–11 (`Exp 1–24`) began from an earlier hypothesis putting quantum mechanics at the bottom and testing how QM scales up into GR and the dark sector. In Waves 12–14 (`Exp 25–29`, [`COMPUTATIONAL_SPACETIME.md`](COMPUTATIONAL_SPACETIME.md), [`SUPERDETERMINISTIC_SPACETIME.md`](SUPERDETERMINISTIC_SPACETIME.md), [`explainer/index.html`](explainer/index.html)), the project pivoted to a deterministic state-machine baseline (`s(t+1) = F(s(t))`) with space and time emergent rather than fundamental; the earlier experiments remain in the corpus as quantitative benchmarks of the emergent quantum-to-GR and beyond-GR layers.

![Grand Multi-Scale Synthesis Across 29 Experiments and 590 Lean 4 Theorems](plots/exp20_grand_synthesis_quantum_to_gr.png)

---

## Executive Verdict (Strict Epistemic Honesty)

> **We do NOT claim to have solved quantum gravity or found a complete theory of everything.** See [`AUDIT.md`](AUDIT.md) for the complete 5-tier epistemic classification (`LEAN-VERIFIED`, `PROVEN-ANALYTICAL`, `NUMERICAL-TOY`, `LITERATURE-BRIDGE`, `OPEN-OBSTRUCTION`) and 20 explicitly triggered failure modes.

1. **The Fundamental Baseline — Information, Discrete States & Update Rules (`COMPUTATIONAL_SPACETIME.md`, `Exp 11, 21, 25–29`, Lean Waves 12 & 14):** Starting purely from unlabeled states and local update rules $s(t+1)=F(s(t))$ with no fundamental space or time, unlabeled relational causal posets recover emergent geometry with exact zero relabeling error (`Exp 29`, `causalChain_iso_preserves`); Church-Rosser confluent rewrite rules guarantee foliation-independent causal DAGs (`std = 0.00`) and coordinate-free Ollivier-Ricci curvature (`Exp 26`); Lorentzian causal sets recover $D = 4.006 \pm 0.057$ (`Exp 11`); and the Lorentzian IKKT matrix model shows spontaneous temporal locality & Myers-stabilized 3+1D emergence (`3D/extra = 30.9×`, while honestly revealing pure-bosonic 1+1D collapse, `Exp 27`). Fixed static spatial grids fail Fermi-LAT GRB 090510 & `+17.8` dex CPS clock bounds (`Exp 21`, `Exp 27`), proving any viable update substrate must be background-independent and causally Lorentz-protected.
2. **The Quantum Fork — Unitary Phase vs. Superdeterminism (`SUPERDETERMINISTIC_SPACETIME.md`, `Exp 25, 28–29`, Lean Waves 12–14):** Generic measurement-independent classical cellular automata ('t Hooft) and positive multiway trees (Wolfram) **fail Bell's inequality and destructive interference** regardless of alphabet size ($d \in \{2,3,5,7,11\}$ all locked at $S \le 2$, `nonbinary_cannot_escape_bell`). Reproducing quantum Tsirelson correlations ($S = 2\sqrt{2}$) forces a sharp mechanism fork:
   - **Unitary Phase Rules (QCA, `Exp 25`):** Local unitary coin-shift rules recover exact Dirac dynamics (`slope = 2.014`), strict Lieb-Robinson light cones (`P_out = 0.0`), $S = 2\sqrt{2}$, and clock-throttled GR Shapiro geodesics (`0.24%` err).
   - **Superdeterministic Ontological Mode (`Exp 28–29`):** Keeping 100% definite classical states while breaking measurement independence ($\rho(\lambda\mid a,b)\neq\rho(\lambda)$) reproduces exact singlet correlations $-\cos(\Delta\theta)$ (`err = 4.4e-16`), Tsirelson $S = 2\sqrt{2}$ at Hall's proven minimum $D_{\text{TV}} = (\sqrt{2}-1)/3 = 0.1381$ (`I = 0.0463 bits`) with **exact zero FTL signaling** (`0.0e+00`), exact Mach-Zehnder Born interference (`0.0e+00` err) on an `N=64` cogwheel (`branch = 0.0e+00`), and alphabet-independent base-$d \in \{2,3,5,8,16\}$ deterministic GR Shapiro delay (`0.027%` err, cross-base spread `slope = 1.000`) — while proving its exact dynamical costs: knife-edge FTL signaling leakage $|\Delta P_{\text{sig}}| = \epsilon$, local chaotic washout $S(0)=2.828 \to S(20)=2.0002$ ($\lambda_{\text{eff}}=0.4114$, `chaos_bernoulli_chsh_ceiling`), and classical-gravity BMV equivalence iff $D_{\text{TV}} \ge 0.1381$.
3. **Emergent General Relativity & the Mesoscopic Attractor Valley (`THEORY.md`, `Exp 1–11, 15, 17, 19–24`, Lean Waves 1–11):** Across a vast mesoscopic attractor valley ($L_* = \sqrt{\ell_P L_H} \approx 47.06\,\mu\text{m}$, residual $O(a/\mathcal{R}_c)$, verified across 20 independent scaling laws to **`0.089%` median relative error**, 19 invariants `≤ 1.49 × 10⁻¹²`, and **590 / 590 zero-sorry Lean 4 theorems**), clock-throttled discrete updates and emergent wavepackets converge to GR geodesics, Shapiro delay & $4GM/c^2b$ light bending; timeless Page-Wootters states recover Schrödinger flow & gravitational redshift; microscopic GRANIT Airy mass-dependence converges smoothly onto Einstein's Weak Equivalence Principle; area-law entanglement equilibrium yields $G_{\mu\nu} + \Lambda g_{\mu\nu} = 8\pi G_{\text{eff}} T_{\mu\nu}$ with $G_{\text{eff}} = 1/(4\eta)$; Sakharov heat kernels isolate $\int\sqrt{g}\,R$ in the IR; holographic QECC stabilizes bulk geometry doubly exponentially; 4D Reuter-Litim FRG flows from a UV fixed point ($d_s = 2$) to a classical 4D GR plateau ($d_s = 4$); and regular-core black holes resolve Einstein's $r=0$ singularity while matching Schwarzschild at large $r$.
4. **Where Einstein's GR Can Fail — Dark Energy & Dark Matter (`BEYOND_GR_DARK_SECTOR.md`, `Exp 12–14, 16, 18, 23–24, 27`):**
   - **Open Windows (`Exp 14`):** Precision Solar-System PPN, LLR, and GW170817 lock GR down to $10^{-5}\text{–}10^{-16}$ at intermediate scales, leaving **two open windows**: **IR ultra-low acceleration / Hubble curvature (Dark Matter & Dark Energy)** and **UV black-hole horizons / Planck singularities**.
   - **Dark Energy (`Exp 13, 16, 23, 24, 27`):** Naive QFT + GR overshoots by **$10^{121}\text{–}10^{122}\times$**. Unimodular/Jacobson null-cone decoupling ($T^{\text{vac}}_{\mu\nu}k^\mu k^\nu \equiv 0$) stops UV vacuum energy from gravitating; a finite cosmic horizon caps total state memory at $I_H = \pi(L_H/\ell_P)^2 \approx 2.27\times 10^{122}\text{ bits}$ (`compDE_mul_horizonBits_invariant`), automatically hitting $\rho_{\text{DE}} \sim H_0^2 M_P^2$ (`1.46×` observed); non-local traceless `RT` ($\Lambda \equiv 0, \dot{G}/G \equiv 0, c_{\text{GW}}=c$) & Barrow fractal horizons drive acceleration without bare $\Lambda$; and Asymptotic Safety Type IIIa flows + Swampland thawing quintessence ($\lambda \in [0.5, 0.9]$, $w_0 \in [-0.96, -0.84]$) predict evolving $w(z) > -1$ qualitatively aligned with DESI BAO hints.
   - **Dark Matter (`Exp 12, 16, 18`):** Pure modified GR (Verlinde de Sitter entanglement displacement) nails flat rotation curves & BTFR (`3.999` vs exact `4.000`), but naive additive form violates Saturn ephemerides by `+5.11` dex and baryon-locked modified GR fails the Bullet Cluster & CMB 3rd peak. Hidden-sector wave matter (Fuzzy/BEC solitons) passes the Bullet Cluster and cures NFW cusps, though $10^{-22}\text{ eV}$ hits Lyman-$\alpha$ tension. **Superfluid DM (`Exp 16`)** bridges both via a BEC phase transition at $M_* \approx 2\times 10^{14} M_\odot$ (MOND phonons inside galaxies $\leftrightarrow$ collisionless CDM in clusters).
5. **What Remains Unsolved (Strict Epistemic Boundaries):** Deep barriers remain open and are rigorously proven/stress-tested here: (i) Weinberg-Witten spin-2 obstruction on fixed Minkowski backgrounds, (ii) Collins-Perez-Sudarsky 1-loop UV$\to$IR lattice Lorentz violation (`+17.8` orders of magnitude above clock bounds without causal-set/custodial protection), (iii) spontaneous background-independent 3+1D emergence (only `36.7%` of rewrite rules are manifold-like; IKKT requires the 10D fermionic Pfaffian), (iv) finding a local non-contractive dynamical law that generates superdeterministic correlations without fine-tuning or FTL leakage, and (v) strong-field nonlinear backreaction, black-hole unitarity, wormhole complexity saturation, and macroscopic superposition dynamics (testable via BMV interferometry).

---

## Repository Architecture

| File / Directory | Purpose |
|---|---|
| [`explainer/index.html`](explainer/index.html) | Minimal 3Blue1Brown-style interactive 7-scene visual explainer walking bottom-up from the state-update foundation (`Foundation → Spacetime → Quantum → Gravity → Black Holes → Dark Matter → Dark Energy`; open directly offline in any browser) |
| [`COMPUTATIONAL_SPACETIME.md`](COMPUTATIONAL_SPACETIME.md) | Core state-machine / information-update ontology ('t Hooft CA, QCA, Wolfram causal-invariant rewriting, Lorentzian IKKT 3+1D emergence) & master predictions table |
| [`SUPERDETERMINISTIC_SPACETIME.md`](SUPERDETERMINISTIC_SPACETIME.md) | Superdeterministic Ontological Mode (Hall $2+6D_{\text{TV}}$ tight no-signaling model, 't Hooft cogwheel Born rule, base-$d$ deterministic GR geodesics, BMV equivalence & dynamical chaos audit) |
| [`AUDIT.md`](AUDIT.md) | Complete formal epistemic audit of all 29 experiments, 590 Lean 4 theorems, axiom hygiene, and 20 failure modes |
| [`THEORY.md`](THEORY.md) | Formal mathematical reference for the emergent QM$\to$GR convergence layer & no-go theorems (Stage 1–3 comparative baseline) |
| [`BEYOND_GR_DARK_SECTOR.md`](BEYOND_GR_DARK_SECTOR.md) | Theoretical & observational analysis of Beyond-GR precision windows and emergent Dark Matter / Dark Energy mechanisms (Wave 4 baseline) |
| [`PLAN.md`](PLAN.md) | Research architecture, 5-tier epistemic policy, and Waves 1–14 roadmap |
| `experiments/` | 29 deterministic, self-contained Python 3 / NumPy / SciPy simulations + zero-dependency dark-mode plotting library (`darkplot.py`) |
| `plots/` | 32 visually inspected publication-grade dark-mode PNG figures (`exp1_*` through `exp29_*`) |
| `results/` | Raw reproducible JSON numerical artifacts for all 29 experiments (`exp1_data.json` – `exp29_data.json`) |
| `lean/` | Self-contained Lean 4 (`v4.37.1`, zero external dependencies) formal verification suite (**22 library modules + `Audit.lean`, 9,191 lines, 590 / 590 zero-sorry theorems**) |

---

## Complete Catalog of Numerical Experiments (`Exp 1 – Exp 29`)

| # | Experiment | Core Result | Script / Plot / Data |
|---:|---|---|---|
| 1 | **Entanglement Geometry & Curvature Backreaction** | $d=1,2,3$ Gaussian lattice MI metric, Ollivier-Ricci/Regge backreaction, Yukawa screening vs criticality, energy err $8.2\times 10^{-14}$ | [code](experiments/exp1_entanglement_curvature.py) · [fig1](plots/exp1_entanglement_geometry.png) · [fig2](plots/exp1_curvature_backreaction.png) · [json](results/exp1_data.json) |
| 2 | **Wavepacket $\to$ GR Geodesic Convergence** | Exact unitary Schwarzschild radial slope `0.995` ($R^2=0.99996$, unitarity $1.2\times 10^{-13}$), 2D $4GM/c^2b$ light bending, Shapiro lag, redshift | [code](experiments/exp2_wavepacket_geodesic.py) · [fig1](plots/exp2_geodesic_convergence.png) · [fig2](plots/exp2_light_bending_shapiro.png) · [json](results/exp2_data.json) |
| 3 | **Entanglement First Law & Jacobson Constraint** | Exact $\delta S = \delta\langle K\rangle$ (symplectic $8.6\times 10^{-16}$), $D(\rho\|\sigma) \propto \epsilon^{1.998}$, $d=2,3$ area law & CFT modular $K_B$ convergence | [code](experiments/exp3_jacobson_first_law.py) · [fig1](plots/exp3_first_law_area_law.png) · [fig2](plots/exp3_modular_jacobson.png) · [json](results/exp3_data.json) |
| 4 | **Sakharov Heat-Kernel Induced Gravity** | Discrete curved $S^2$, ellipsoid, $T^2$, $S^4$ Seeley-DeWitt $a_0$ ($\Lambda$) & $a_1$ ($\int R$ Einstein-Hilbert) recovery + UV $\Lambda$ divergence | [code](experiments/exp4_sakharov_heat_kernel.py) · [fig](plots/exp4_sakharov_heat_kernel.png) · [json](results/exp4_data.json) |
| 5 | **Adversarial Breakdown Suite** | Volume-law thermal collapse, $1/r^\alpha$ non-local breakdown, near-horizon Ehrenfest explosion, semiclassical cat-state failure | [code](experiments/exp5_adversarial_stress_tests.py) · [fig](plots/exp5_adversarial_stress_tests.png) · [json](results/exp5_data.json) |
| 6 | **Decoherence & Pointer-State Einselection** | Exact Lindblad cat decay $\Gamma \propto d^{2.007}$ (trace err $1.0\times 10^{-14}$); Zurek-Paz QSD rescues classical GR trajectories past $t_E$ | [code](experiments/exp6_decoherence_einselection_gr.py) · [fig](plots/exp6_decoherence_einselection_gr.png) · [json](results/exp6_data.json) |
| 7 | **3D Nonlinear ADM $1/r$ & Lattice Spin-2 Graviton** | 3D Lichnerowicz $1/r$ & fold ($\alpha_c=0.274$), Schrödinger-Newton $R_{50}\propto M^{-3.000}$, spin-2 IR isotropy slope `2.0000` | [code](experiments/exp7_emergent_newton_graviton.py) · [fig](plots/exp7_emergent_newton_graviton.png) · [json](results/exp7_data.json) |
| 8 | **Holographic RT, AdS$_3$ Kinematic Space & BTZ** | Critical Ising ($c_{\text{fit}}=0.500005$), AdS$_3$ kinematic-space convergence slope `-2.070`, thermal-to-BTZ horizon crossover | [code](experiments/exp8_holographic_rt_btz.py) · [fig](plots/exp8_holographic_rt_btz.png) · [json](results/exp8_data.json) |
| 9 | **Unruh-Hawking Horizons & Classical BH Limit** | Bisognano-Wichmann slope `-2.007`, PG Hawking-partner ridge MAE `0.375` sites, macroscopic $T_H\propto M^{-1.000}$, $L_H\propto M^{-2.000}$ | [code](experiments/exp9_unruh_hawking_horizon.py) · [fig](plots/exp9_unruh_hawking_horizon.png) · [json](results/exp9_data.json) |
| 10 | **Quantum Cosmology: WDW$\to$FLRW & Planck Bounce** | WDW$\to$FLRW slope `0.975` (unitarity $2.6\times 10^{-15}$), LQC bounce ($\rho_{\max}/\rho_c = 0.762$), Birrell-Davies creation err $1.8\times 10^{-7}$ | [code](experiments/exp10_quantum_cosmology_flrw.py) · [fig](plots/exp10_quantum_cosmology_flrw.png) · [json](results/exp10_data.json) |
| 11 | **Lorentzian Causal Sets & Benincasa-Dowker Action** | Pure causal order $\to D=4.006\pm 0.057$, proper time $r=0.9999/0.996$, smeared BD action slope `0.892` ($r=0.984$), `915×` Sorkin UV suppression | [code](experiments/exp11_causal_set_lorentzian_gr.py) · [fig](plots/exp11_causal_set_lorentzian_gr.png) · [json](results/exp11_data.json) |
| 12 | **Dark Matter QM Scale-Up (Verlinde vs Fuzzy Soliton)** | Verlinde BTFR `3.9991` (Saturn `+5.11 dex` FAIL); 3D Schrödinger-Poisson soliton $r_c\propto\hbar^{2.001}$, Schive $R^2\ge 0.99996$; Bullet Cluster wave DM $\Delta x=4.727$ vs Mod-GR `0.000` | [code](experiments/exp12_dark_matter_qm_scaleup.py) · [fig](plots/exp12_dark_matter_qm_scaleup.png) · [json](results/exp12_data.json) |
| 13 | **Dark Energy QM Scale-Up (CKN, Unimodular, Non-Local)** | QFT $5.6\times 10^{120}$ overshoot vs CKN `-2.0000` (`1.46×` obs), null-cone flux $8.9\times 10^{-15}$, Maggiore `RR` ($1.5\times 10^{-12}$ resid, `115.6×` LLR FAIL), Padmanabhan/Barrow/RVM | [code](experiments/exp13_dark_energy_qm_scaleup.py) · [fig](plots/exp13_dark_energy_qm_scaleup.png) · [json](results/exp13_data.json) |
| 14 | **Beyond-GR Precision Falsifiability Map** | Exact PPN orbits ($f(R)$ 25% bending error, Cassini $\omega_{\text{BD}}>43{,}476$), 58-decade screening/Donoghue map, GW170817 $|c_T/c-1|<4.2\times 10^{-16}$, phase diagram | [code](experiments/exp14_beyond_gr_precision_tests.py) · [fig](plots/exp14_beyond_gr_precision_tests.png) · [json](results/exp14_data.json) |
| 15 | **BMV Tabletop Quantum Gravity Entanglement Witness** | 4×4 Lindblad BMV hits Tsirelson $S_{\text{CHSH}}=2.8284$ vs classical LOCC `2.0000` ($C\le 3.6\times 10^{-7}$), Goldilocks $m^*=1.18\times 10^{-14}\text{ kg}\to$ GR, Oppenheim floor | [code](experiments/exp15_bmv_quantum_gravity_witness.py) · [fig](plots/exp15_bmv_quantum_gravity_witness.png) · [json](results/exp15_data.json) |
| 16 | **Superfluid DM Phase Transition & Traceless `RT` vs DESI** | BEC transition at $M_*=1.99\times 10^{14} M_\odot$ (MW $f_{\text{BEC}}=0.9995$, Cluster `0.000`); Maggiore traceless `RT` ($\Lambda=0, \dot{G}/G=0, c_{\text{GW}}=c, w_0=-1.055$, cons $3.6\times 10^{-15}$) vs DESI BAO | [code](experiments/exp16_superfluid_dm_and_desi_de.py) · [fig](plots/exp16_superfluid_dm_and_desi_de.png) · [json](results/exp16_data.json) |
| 17 | **Quantum Black-Hole Page Curve & GW Horizon Echoes** | 12-qubit Page curve err `0.0068 bits`, Hayden-Preskill `0.27→1.94 bits`, Regge-Wheeler QNM $0.3689-0.0890i$, echo cavity slope `2.0004` (`0.02%` err) | [code](experiments/exp17_quantum_black_hole_page_curve.py) · [fig](plots/exp17_quantum_black_hole_page_curve.png) · [json](results/exp17_data.json) |
| 18 | **CMB 3rd-Peak Crucible, Fuzzy Jeans & Lensing Slip** | Tight-coupling CMB (CDM $z_{\text{eq}}=3430$ vs Baryons $536$), Fuzzy DM $k_{1/2}\propto m^{0.478}$ ($10^{-22}\text{ eV}$ `0.024` at $k=8$), $f(R)$ slip $\eta\to 0.501, \Sigma/\mu\to 0.750$ | [code](experiments/exp18_emergent_gravity_cmb_and_lensing.py) · [fig](plots/exp18_emergent_gravity_cmb_and_lensing.png) · [json](results/exp18_data.json) |
| 19 | **Holographic Quantum Error Correction (ADH & HaPPY)** | 3-qutrit ADH & `[[5,1,3]]` HaPPY exact Harlow RT (`1e-15`), bulk erasure reconstruction (`5.7e-16`), `0→2 bit` wedge jump, doubly-exponential $1.86\times 10^{-42}$ error at $L=5$ | [code](experiments/exp19_quantum_error_correction_holography.py) · [fig](plots/exp19_quantum_error_correction_holography.png) · [json](results/exp19_data.json) |
| 20 | **Grand 61-Decade Multi-Scale Convergence Synthesis** | Live meta-audit across corpus: 20 scaling laws median err `0.089%`, 19 invariants $\le 1.49\times 10^{-12}$, $L_*=47.06\,\mu\text{m}$ GR valley, **590/590 Lean suite** | [code](experiments/exp20_grand_synthesis_quantum_to_gr.py) · [fig](plots/exp20_grand_synthesis_quantum_to_gr.png) · [json](results/exp20_data.json) |
| 21 | **CPS Lattice Lorentz Violation & Nonlinear Regge Closure** | 1-loop 3D lattice LIV plateau $c_{\text{CPS}}=11.2673$ (Ward err $2.0\times 10^{-8}$, **`+17.8 dex` clock violation**); 2+1D nonlinear Regge error `0.24% → 81.0%` near closure | [code](experiments/exp21_cps_lorentz_and_nonlinear_regge.py) · [fig](plots/exp21_cps_lorentz_and_nonlinear_regge.png) · [json](results/exp21_data.json) |
| 22 | **Page-Wootters Emergent Time & Susskind Complexity** | Timeless WDW state (`3.7e-14`) $\to$ Schrödinger flow (`4.8e-15`) & exact GR redshift, clock entanglement (`7.8e-16`); chaotic GUE Krylov saturates at `0.967 × (D-1)/2` | [code](experiments/exp22_emergent_time_page_wootters_and_complexity.py) · [fig](plots/exp22_emergent_time_page_wootters_and_complexity.png) · [json](results/exp22_data.json) |
| 23 | **Asymptotic Safety FRG Flow & Quantum WEP** | 4D Reuter-Litim UV FP $(0.7073, 0.1932)$ (`0.00e+00`), $d_s: 4.000\to 2.000$, $G$ plateau (`9.3e-5`); GRANIT Airy zeros (`2.5e-5`), WEP floor $\langle z\rangle_1\propto m^{-0.6667}$ | [code](experiments/exp23_asymptotic_safety_rg_and_wep.py) · [fig](plots/exp23_asymptotic_safety_rg_and_wep.png) · [json](results/exp23_data.json) |
| 24 | **BH Singularity Resolution & Swampland Dark Energy** | Hayward regular BH core $K_{\max}=24/\ell^4$ (`3.5e-7`), Schwarzschild convergence `r^-2.9975`, remnant $M_c=1.299\,\ell_P$ ($T_H\to 0$); Swampland thawing ODE (`7.8e-11`, $w_0\in[-0.96,-0.84]$) | [code](experiments/exp24_singularity_resolution_and_swampland.py) · [fig](plots/exp24_singularity_resolution_and_swampland.png) · [json](results/exp24_data.json) |
| 25 | **QCA Dirac, 't Hooft CA vs Bell & Clock-Throttled GR** | 't Hooft embed `2.8e-15` vs LHV `2.000` vs QCA `2.828`; Dirac QCA `P_out=0.0` (`slope 2.014`); clock-throttled curved QCA Shapiro `12.503` vs `12.472` (`0.24%` err, unitarity `2.7e-15`) | [code](experiments/exp25_qca_dirac_and_thooft_ca.py) · [fig](plots/exp25_qca_dirac_and_thooft_ca.png) · [json](results/exp25_data.json) |
| 26 | **Wolfram-Style Rule Rewriting & Causal Invariance** | Confluent `BA->AB` `std=0.00` (40 foliations) vs `17` finals; coordinate-free $d_H\to 1.757$; `+36` rewrite defect $\Delta\kappa_{\text{OR}}=-0.133$ ($r=-0.952$); `11/30` manifold; positive multiway `V=0.00` | [code](experiments/exp26_wolfram_hypergraph_causal_invariance.py) · [fig](plots/exp26_wolfram_hypergraph_causal_invariance.png) · [json](results/exp26_data.json) |
| 27 | **Lorentzian IKKT 3+1D Emergence & Predictions Map** | Matrix locality `71.7×`, bosonic 1D collapse (`5.56×`) vs Myers 3+1D (`30.9×`); GRB 090510 falsifies `n=1` CA (`1.163s`) vs `n=2` QCA (`6.5e-18s`); Holometer `636×` Hogan; 8-channel scorecard | [code](experiments/exp27_background_independent_3plus1d_emergence.py) · [fig](plots/exp27_background_independent_3plus1d_emergence.png) · [json](results/exp27_data.json) |
| 28 | **Superdeterministic Ontological Micro-Model & GR** | Hall-tight 8-state $S=2.8284$ ($D_{\text{TV}}=0.1381$, `0.0463 bits`, no-sig `0.0e+00`), singlet `4.4e-16`; 't Hooft cogwheel Born `0.0e+00`; det-CA GR Shapiro `0.027%` (`slope 1.015`); FTL leak `1.0000` | [code](experiments/exp28_superdeterministic_ontological_gr.py) · [fig](plots/exp28_superdeterministic_ontological_gr.png) · [json](results/exp28_data.json) |
| 29 | **Pre-Binary $d$-ary State Machines & Dynamical Local SD** | $d\in\{2,3,5,7,11\}$ Bell locked `2.000` (`4.4e-16`), unlabeled poset $D_{\text{MM}}=2.004$ (`0.0` relabel err); chaotic local map $F_{1/6}$ washes $S\to 2.0002$ ($\lambda_{\text{eff}}=0.411, R^2=0.9985$); base-$d$ GR Shapiro `0.027%` (`spread slope 1.000`) | [code](experiments/exp29_prebinary_and_dynamical_sd.py) · [fig](plots/exp29_prebinary_and_dynamical_sd.png) · [json](results/exp29_data.json) |

---

## Reproducing All Results & Formal Proofs

### 1. One-Command Full Verification Harness (`verify_all.sh`)
```bash
# Zero-cache Lean 4 build (590/590 theorems) + axiom audit + Python/JSON/PNG integrity check (~25s):
./verify_all.sh

# Full end-to-end reproduction including re-executing all 29 numerical experiments (~4 min):
./verify_all.sh --run-all
```

### 2. Machine-Check All 590 Lean 4 Theorems (Zero-Cache Build + Axiom Audit)
```bash
cd lean
lake clean && lake build
lake env lean QuantumGR/Audit.lean
```
Expected result: `Build completed successfully (49 jobs)`, 590 `#print axioms` lines, **0 `sorry`, 0 `native_decide`, 0 custom axioms** (`207` strictly axiom-free, `383` standard core axioms only).

### 3. Re-Run Individual Numerical Experiments & Interactive Explainer
```bash
# Open the self-contained 3b1b interactive explainer directly in any browser (zero external dependencies):
open explainer/index.html

# Run individual experiments (each regenerates its plot in plots/ and raw JSON in results/):
python3 experiments/exp20_grand_synthesis_quantum_to_gr.py
python3 experiments/exp25_qca_dirac_and_thooft_ca.py
python3 experiments/exp26_wolfram_hypergraph_causal_invariance.py
python3 experiments/exp27_background_independent_3plus1d_emergence.py
python3 experiments/exp28_superdeterministic_ontological_gr.py
python3 experiments/exp29_prebinary_and_dynamical_sd.py

# Or reproduce all 29 experiments sequentially:
for f in $(ls experiments/exp*.py | sort -V); do python3 "$f" || exit 1; done
```
