# What to Read

This guide points a mathematical referee to the exact files needed to verify that the Lean formalization matches the paper *Radial Velocity in Linearized Pipe Flow Can Grow by the Cube Root of the Reynolds Number at Prescribed Times* (version 1), including exact hypothesis boundaries.

All hypotheses appear in the theorem signatures in `Statements.lean` (and `PipeRadialGrowthChallenge.lean`) and are summarized in `CLAIM_MAP.tsv`. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Check the statements and definitions (no proof reading needed)

1. **`PipeRadialGrowth/Defs/Core.lean`**:
   - Weighted radial spaces and norms: `radL2Sq`, `radL2`, `radVkSq`, `radVk`, `modalZ`, `modalHkSq`, `modalHk`, `radPair`.
   - Differential operators and base flow: `radBaseB`, `radBaseB'`, `radDk`, `radLapZ`, `radFk`, `expFactor`, `coeffA`, `oscDataR`, `modalOpNorm` (supremum over dense core data `R₀ ∈ C^∞_c(0, 1)`).
   - Typed hypothesis structures (zero custom axioms):
     - `ModalLinearFlow`: modal no-slip Stokes flow on core data `R₀ ∈ C^∞_c(0, 1)` + auxiliary Dirichlet heat equation `P_τ = ν D_k P - i B P` with raw weak-form identities and `C₀` continuity at `t = 0`.
     - `PipeLinearEvolution`: packages `evolPeriodic` and `evolInfinite` directly via the modal radial evolution identities `evolPeriodic_mode` (real conjugate-mode pair) and `evolInfinite_band` (frequency-band packet), without tying them to a separate 3D linearized pipe PDE `(1.1)`.
     - `AxiallyIndependentNSSystem` and `IsGlobalStrongAxIndepPertNS`: 2D Navier–Stokes + linear scalar streak solutions on the unit disk `𝔻`, directly including the post-cancellation transverse and axial `L²` energy identities (`trans_energy`, `axial_energy`) rather than deriving energy cancellation from the PDEs.
   - Disk and pipe function spaces: `IsSmoothPeriodicPipeField`, `IsSmoothInfinitePipeField`, `IsAxisymmetricNoSwirl`, `IsNoSlipPipe`, `IsDivFreePipe`.
2. **`PipeRadialGrowth/Paper/Statements.lean`** (identical to **`PipeRadialGrowthChallenge.lean`**):
   - All 8 public theorems corresponding to Theorem 1.1 (`(1.4)`, `(3.3)`, `(1.6)`), Corollary 1.2 (periodic & infinite), Lemma 2.1 (`(2.3)`, stated for smooth compactly supported core data `R₀ ∈ C^∞_c(0, 1)` and real cutoff `ζ`), and Proposition 4.1 (excursion/decay & small data).
3. **`CLAIM_MAP.tsv`**:
   - One-to-one table mapping each paper equation and claim to its Lean declaration and explicit scope note.

## 2. Check the non-vacuous witnesses

- **`PipeRadialGrowth/Proofs/Witnesses.lean`**: compiles concrete witnesses showing that `coreBumpC`, `liftRollB0`, `radBaseB'`, `expFactor`, and `lambda1Disk` are nontrivial and satisfy their stated regularity and positivity properties.

## 3. Check the machine verification

Run `./scripts/check.sh` and `lake env lean PrintAxioms.lean`. All 8 declarations depend only on Lean's three standard axioms.

- **Lean 4 kernel (`v4.37.1`)**: typechecks all modules and proofs directly.
- **Comparator (`lake comparator --config comparator.json`)**: builds `PipeRadialGrowthChallenge` and `PipeRadialGrowthSolution` in a sandbox and verifies that every named theorem in the solution matches the exact statement in the challenge and uses only the permitted standard axioms.
- **nanoda (`0.4.31` bundled and `0.4.32` standalone)**: independent type checker replaying the exported proof terms outside Lean's own kernel.
