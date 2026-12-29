<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved from typed PDE evolution interfaces, including short modal and energy-cancellation steps of this paper's own proof (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs typecheck in Lean's kernel | passed |
| nanoda | an independent proof checker | passed |
| Comparator | the 8 compared theorems match their stated Lean declarations in PipeRadialGrowthChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pipe_flow_radial_growth/
<!-- LIVE-LINKS-END -->

# PipeRadialGrowth

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_pipe_flow_radial_growth).

> **Radial Velocity in Linearized Pipe Flow Can Grow by the Cube Root of the Reynolds Number at Prescribed Times**
> Dave Goel (version 1; DOI `10.5281/zenodo.25672146`)

## What is proved

All eight public statements corresponding to the paper's numbered results are formalized in Lean `v4.37.1` (Mathlib `v4.37.1`) using only Lean's three standard axioms, with zero `sorry` and zero custom axiom declarations, parameterized by the explicit typed PDE hypothesis structures listed below:

- **Theorem 1.1** (`theorem_1_1_sharp_norm`, `theorem_1_1_first_order`, `theorem_1_1_expansion`): sharp leading operator norm `(1.4)` (over dense core data `C^∞_c(0, 1)`), first-order observation pairing `(1.6)`, and arbitrary-order phase-conjugated expansion `(3.3)`.
- **Corollary 1.2** (`corollary_1_2_periodic`, `corollary_1_2_infinite`): radial velocity gain `≥ c ν^{-1/3}` at prescribed time `a ν^{-1/3}` for smooth real unit-norm axisymmetric no-slip divergence-free perturbations in both periodic and infinite pipes.
- **Lemma 2.1** (`lemma_2_1_localized_adjoint`): interior vorticity equation `(2.1)`, linear energy bound `(2.2)`, and localized reverse-time adjoint observation identity `(2.3)` via an exponential Agmon weight, proved for smooth compactly supported radial core data `R₀ ∈ C^∞_c(0, 1)` (the completion extension to all `u(0) ∈ H_k` is not separately formalized; the cutoff `ζ` is real-valued `IsRealRadialCore ζ`).
- **Proposition 4.1** (`proposition_4_1_excursion_decay`, `proposition_4_1_small_data`): nonlinear axially independent lift-up excursion of fixed `L²` size from `C_m ν` data in every `H^m`, exponential decay to laminar flow via the disk Poincaré inequality, and the `o(ν) → o(1)` small-data bound.

## Typed hypotheses and scope

To avoid custom axioms, classical PDE evolution inputs and certain modal/energy-balance identifications (including short steps of this paper's own proof) are packaged as explicit typed hypothesis structures in `PipeRadialGrowth/Defs/Core.lean`; these typed inputs are assumed as hypotheses and are not proved in this repository:

- **`ModalLinearFlow`**: modal no-slip Stokes flow `(solR, solZ, solP)` on core data `R₀ ∈ C^∞_c(0, 1)` (with `C₀`-continuity at `t = 0`, interior smoothness, PDEs, and Stokes energy balance) together with the auxiliary Dirichlet heat equation `P_τ = ν D_k P - i B P` and its raw weighted / forced-error weak-form identities.
- **`PipeLinearEvolution`**: packages the periodic and infinite pipe linear evolutions `evolPeriodic` / `evolInfinite` directly via their modal radial evolution formulas `evolPeriodic_mode` (real conjugate-mode pair evolving via `solR`) and `evolInfinite_band` (compactly supported frequency-band packet evolving via `solR`), without separately defining the 3D linearized pipe PDE `(1.1)` or proving modal decoupling from `(1.1)`.
- **`AxiallyIndependentNSSystem` and `IsGlobalStrongAxIndepPertNS`**: package global strong 2D Navier–Stokes and linear scalar streak solutions on the unit disk `𝔻` together with the post-cancellation transverse and axial `L²` energy identities (`trans_energy`, `axial_energy`), rather than deriving 2D integration-by-parts energy cancellation from `trans_eq`, `axial_eq`, `div_free`, and `no_slip`.

All remaining paper-specific arguments—the `H_k` / `V_k` norm identity `(1.3)` on `C^∞_c(0, 1)` (without constructing the form closure or cutoff density of smooth modes), dual norm identity, smooth cutoff and 1-Lipschitz distance function, interior vorticity derivation `(2.1)`, linear energy inequality `(2.2)`, Agmon weighted estimate and localized adjoint identity `(2.3)` on core data, phase-conjugated recurrence `(3.1)` and `V_k` error contraction, oscillatory data expansion `(3.3)` and sharp norm `(1.4)`, conjugate-mode periodic and Plancherel frequency-band norm identities and radial lower bounds, disk Poincaré inequality, nonradial roll construction, FTC initial-slope excursion `w(τ)/τ → 2 x · b₀`, and exponential decay / `o(ν) → o(1)` small-data bounds—are proved in full.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the reviewer reading guide and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the claim-by-claim map.

## Repository layout

- `PipeRadialGrowth/Defs/Core.lean` — definitions, norms, operators, and typed PDE evolution structures.
- `PipeRadialGrowth/External/FourierPlancherelL1L2.lean` — vendored Apache-2.0 Plancherel identity on `ℝ` (see `NOTICE`).
- `PipeRadialGrowth/Proofs/RadialCore.lean` — radial bump construction, `H_k`/`V_k` form identity, dual norm, smooth cutoff and distance function, oscillatory data bounds.
- `PipeRadialGrowth/Proofs/DiskPoincare.lean` — first Dirichlet eigenvalue / Poincaré inequality on the unit disk `𝔻`.
- `PipeRadialGrowth/Proofs/VorticityAndAdjoint.lean` — Section 2: vorticity equation `(2.1)`, energy inequality `(2.2)`, Lemma 2.1 `(2.3)` on core data.
- `PipeRadialGrowth/Proofs/ExpansionAndMain.lean` — Section 3: recurrence `(3.1)`, error bounds, Theorem 1.1 `(1.4)`, `(3.3)`, `(1.6)`.
- `PipeRadialGrowth/Proofs/RadialGain.lean` — Section 1: Corollary 1.2 for periodic and infinite pipes.
- `PipeRadialGrowth/Proofs/NonlinearLiftUp.lean` — Section 4: Proposition 4.1 (excursion, decay, and small-data bound).
- `PipeRadialGrowth/Proofs/Witnesses.lean` — compiled non-vacuous witnesses for concrete constructions.
- `PipeRadialGrowth/Paper/Statements.lean` — public Lean theorem statements (with core-data scope in Lemma 2.1 and `modalOpNorm`, as detailed above and in `CLAIM_MAP.tsv`).
- `PipeRadialGrowthChallenge.lean` / `PipeRadialGrowthSolution.lean` / `comparator.json` — Comparator verification harness.
- `PrintAxioms.lean` — prints kernel axiom dependencies for all 8 mapped declarations.
- `CLAIM_MAP.tsv` — correspondence between paper claims and Lean declarations.
- `WHAT_TO_READ.md` — concise reviewer reading guide.

## How to verify

Install Lean via `elan` (which picks up the toolchain in `lean-toolchain`), then from this folder run:

```bash
./scripts/check.sh
```

Expected final line: `PASS Build, source scan and mapped declaration audit.`

To verify statement equality and independent kernel checking with Comparator:

```bash
lake comparator --config comparator.json
```

Expected final line: `Your solution is okay!`

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE` and `NOTICE`.
