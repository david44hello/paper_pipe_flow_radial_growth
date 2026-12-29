-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Core definitions and classical PDE interfaces for radial amplification in pipe flow

All definitions referenced by the formal statements of Theorem 1.1, Corollary 1.2,
Lemma 2.1, and Proposition 4.1 (version v1 of the paper) live in this single module.
Classical PDE existence, regularity, weak-form, and energy-balance interfaces are stated
as explicit typed hypothesis structures rather than axioms:
- `ModalLinearFlow` specifies the modal linear evolution on smooth compactly supported core
  data `R₀ ∈ C^∞_c(0, 1)` (so `lemma_2_1_localized_adjoint` is proved on core data rather
  than all kinetic data `H_k`) and the reverse-time adjoint evolution with weighted and
  forced-error weak-form identities.
- `PipeLinearEvolution` specifies the periodic and infinite-pipe linear evolutions together
  with the real conjugate-mode (`evolPeriodic_mode`) and frequency-band (`evolInfinite_band`)
  modal evolution formulas directly rather than deriving them from the 3D linearized pipe
  equation `(1.1)`.
- `AxiallyIndependentNSSystem` and `IsGlobalStrongAxIndepPertNS` include the post-cancellation
  transverse and axial energy identities (`trans_energy`, `axial_energy`, and the corresponding
  `b`/`w` energy derivatives in `solve`) directly rather than deriving energy cancellation
  from the nonlinear perturbation equations.

The paper's analytic proofs built on these interfaces (modal vorticity equation `(2.1)`,
linear energy bound `(2.2)`, Agmon weighted localization, phase-conjugated recurrence and
`V_k` error contraction, sharp `V_k` duality, `Re^{1/3}` gain, conjugate-mode and Plancherel
norm identities, disk Poincaré inequality, small-time lift-up slope, and nonlinear
rescaling/decay) are proved in `PipeRadialGrowth/Proofs/`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PipeRadialGrowth

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace FourierTransform

/-! ## Section 1: Spaces, radial operators, and modal norms -/

/-- Two-dimensional cross-sectional space `ℝ²` with Euclidean norm. -/
abbrev Space2 := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional physical velocity space `ℝ³` with Euclidean norm. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- Open unit disk `𝔻 = {x ∈ ℝ² : x₁² + x₂² < 1}`. -/
def Disk : Set Space2 := {x : Space2 | x 0 ^ 2 + x 1 ^ 2 < 1}

/-- Closed unit disk `clos(𝔻) = {x ∈ ℝ² : x₁² + x₂² ≤ 1}`. -/
def ClosedDisk : Set Space2 := {x : Space2 | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- Radial coordinate `r = √(x₁² + x₂²)` on `ℝ²`. -/
def rad2 (x : Space2) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Base Hagen--Poiseuille profile `V(r) = 1 - r²`. -/
def radBaseV (r : ℝ) : ℝ := 1 - r ^ 2

/-- Modal advection frequency `B(k, r) = k V(r) = k (1 - r²)`. -/
def radBaseB (k r : ℝ) : ℝ := k * radBaseV r

/-- First radial derivative `B'(k, r) = -2 k r`. -/
def radBaseB' (k r : ℝ) : ℝ := -2 * k * r

/-- Second radial derivative `B''(k) = -2 k`. -/
def radBaseB'' (k : ℝ) : ℝ := -2 * k

/-- Diffusion attenuation factor `E(k, a, r) = exp(-a³ (B'(k, r))² / 3)`. -/
def expFactor (k a r : ℝ) : ℝ := Real.exp (-(a ^ 3 * radBaseB' k r ^ 2 / 3))

/-- Bilinear radial pairing `[f, g] = ∫₀¹ f(r) g(r) r dr` on `(0, 1)`. -/
def radPair (f g : ℝ → ℂ) : ℂ :=
  ∫ r in Set.Ioo (0 : ℝ) 1, f r * g r * (r : ℂ)

/-- Squared weighted `L²_r` norm `‖f‖_{L²_r}² = ∫₀¹ |f(r)|² r dr`. -/
def radL2Sq (f : ℝ → ℂ) : ℝ :=
  ∫ r in Set.Ioo (0 : ℝ) 1, ‖f r‖ ^ 2 * r

/-- Weighted `L²_r` norm `‖f‖_{L²_r} = √(∫₀¹ |f(r)|² r dr)`. -/
def radL2 (f : ℝ → ℂ) : ℝ := Real.sqrt (radL2Sq f)

/-- Squared radial form norm `‖f‖_{V_k}² = ∫₀¹ (|f'|² + (r⁻² + k²)|f|²) r dr`. -/
def radVkSq (k : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ r in Set.Ioo (0 : ℝ) 1, (‖deriv f r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) * r

/-- Radial form norm `‖f‖_{V_k} = √(‖f‖_{V_k}²)`. -/
def radVk (k : ℝ) (f : ℝ → ℂ) : ℝ := Real.sqrt (radVkSq k f)

/-- Radial Stokes/vorticity operator `D_k f = f'' + r⁻¹ f' - (r⁻² + k²) f`. -/
def radDk (k : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r - (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * f r

/-- Axial scalar Laplacian `Δ_k Z = Z'' + r⁻¹ Z' - k² Z` for axisymmetric mode `k`. -/
def radLapZ (k : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r - ((k ^ 2 : ℝ) : ℂ) * f r

/-- First-order commutator operator `F = 2 B' ∂_r + B'' + B' / r` (Section 3). -/
def radFk (k : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((2 * radBaseB' k r : ℝ) : ℂ) * deriv f r +
    ((radBaseB'' k + radBaseB' k r / r : ℝ) : ℂ) * f r

/-- Complex smooth radial test space `C^∞_c(0, 1)`. -/
def IsRadialCore (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo (0 : ℝ) 1

/-- Real smooth radial test space `C^∞_c(0, 1)` (used for cutoffs and real amplitudes). -/
def IsRealRadialCore (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo (0 : ℝ) 1

/-- Divergence-free axial amplitude `Z = -(R' + R / r) / (i k)` from `(1.2)`. -/
def modalZ (k : ℝ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  -(deriv R r + R r / (r : ℂ)) / (Complex.I * (k : ℂ))

/-- Squared modal kinetic norm `‖u‖_{H_k}² = ‖R‖_{L²_r}² + ‖Z‖_{L²_r}²` from `(1.3)`. -/
def modalHkSq (R Z : ℝ → ℂ) : ℝ := radL2Sq R + radL2Sq Z

/-- Modal kinetic norm `‖u‖_{H_k} = √(‖R‖_{L²_r}² + ‖Z‖_{L²_r}²)`. -/
def modalHk (R Z : ℝ → ℂ) : ℝ := Real.sqrt (modalHkSq R Z)

/-- Oscillatory initial radial amplitude `R(0) = h exp(i a B / h) χ` from `(1.5)`. -/
def oscDataR (k a h : ℝ) (χ : ℝ → ℂ) (r : ℝ) : ℂ :=
  (h : ℂ) * Complex.exp (Complex.I * ((a * radBaseB k r / h : ℝ) : ℂ)) * χ r

/-- Recurrence amplitudes `A_j(s, r)` defined by `(3.1)`:
`(∂_s + s² (B')²) A_j = -i s F A_{j-1} + D_k A_{j-2}`, `A_j(0, r) = 1_{j=0} ψ(r)`. -/
def coeffA (k : ℝ) (ψ : ℝ → ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0, s, r =>
      ((Real.exp (-(s ^ 3 * radBaseB' k r ^ 2 / 3)) : ℝ) : ℂ) * ψ r
  | 1, s, r =>
      ((Real.exp (-(s ^ 3 * radBaseB' k r ^ 2 / 3)) : ℝ) : ℂ) *
        ∫ σ in (0 : ℝ)..s,
          ((Real.exp (σ ^ 3 * radBaseB' k r ^ 2 / 3) : ℝ) : ℂ) *
            (-Complex.I * (σ : ℂ) * radFk k (coeffA k ψ 0 σ) r)
  | j + 2, s, r =>
      ((Real.exp (-(s ^ 3 * radBaseB' k r ^ 2 / 3)) : ℝ) : ℂ) *
        ∫ σ in (0 : ℝ)..s,
          ((Real.exp (σ ^ 3 * radBaseB' k r ^ 2 / 3) : ℝ) : ℂ) *
            (-Complex.I * (σ : ℂ) * radFk k (coeffA k ψ (j + 1) σ) r +
              radDk k (coeffA k ψ j σ) r)

/-- Order-`N` asymptotic approximation `P_N(τ, r) = exp(-i B τ) ∑_{j=0}^N h^j A_j(h τ, r)`. -/
def approxP (k h : ℝ) (ψ : ℝ → ℂ) (N : ℕ) (τ r : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((radBaseB k r * τ : ℝ) : ℂ)) *
    ∑ j ∈ Finset.range (N + 1), (h : ℂ) ^ j * coeffA k ψ j (h * τ) r

/-! ## Section 2: Classical modal Stokes and Dirichlet heat evolution interface -/

/-- Classical evolution data for the modal linearized pipe flow `(1.1)`–`(1.2)`
and its auxiliary reverse-time Dirichlet heat equation `P_τ = ν D_k P - i B P` on `V_k`.

Every field records a standard textbook existence, regularity, or raw weak-form identity
for the linear parabolic Stokes/heat evolution (no paper-specific arguments):
- Modal Stokes solutions `(R, Z, p)` are smooth on the open half-strip `(0, ∞) × (0, 1)`
  and strongly continuous in `L²_r` as `t ↓ 0`.
- Forced error testing for `e = P - P_approx` requires `P_approx` to be jointly smooth
  with a uniform compact radial support `[δ, 1 - δ] ⊂ (0, 1)`. -/
structure ModalLinearFlow where
  /-- Radial amplitude `R(t, r)` of the modal linearized flow at viscosity `ν` and frequency `k`. -/
  solR : ℝ → ℝ → (ℝ → ℂ) → ℝ → ℝ → ℂ
  /-- Axial amplitude `Z(t, r)` of the modal linearized flow. -/
  solZ : ℝ → ℝ → (ℝ → ℂ) → ℝ → ℝ → ℂ
  /-- Modal pressure amplitude `p(t, r)`. -/
  solP : ℝ → ℝ → (ℝ → ℂ) → ℝ → ℝ → ℂ
  /-- Auxiliary Dirichlet heat solution `P(τ, r)` solving `P_τ = ν D_k P - i B P`, `P(0) = ψ`. -/
  adjP : ℝ → ℝ → (ℝ → ℂ) → ℝ → ℝ → ℂ
  /-- Initial radial datum `R(0) = R₀` on `(0, 1)`. -/
  solR_zero_time : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, solR ν k R₀ 0 r = R₀ r
  /-- Initial axial datum `Z(0) = modalZ k R₀` on `(0, 1)`. -/
  solZ_zero_time : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, solZ ν k R₀ 0 r = modalZ k R₀ r
  /-- Strong `L²_r` continuity of `R(t)` at `t = 0` (`C₀`-semigroup property). -/
  solR_tendsto_zero : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    Tendsto (fun t => radL2 (fun r => solR ν k R₀ t r - R₀ r))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)
  /-- Joint smoothness of `(R, Z, p)` on the open half-strip `(0, ∞) × (0, 1)`. -/
  solR_smooth : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ContDiffOn ℝ ∞ (Function.uncurry (solR ν k R₀)) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)
  solZ_smooth : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ContDiffOn ℝ ∞ (Function.uncurry (solZ ν k R₀)) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)
  solP_smooth : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ContDiffOn ℝ ∞ (Function.uncurry (solP ν k R₀)) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)
  /-- Modal incompressibility `R' + R/r + i k Z = 0` on `(0, ∞) × (0, 1)`. -/
  sol_div_free : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ∀ t > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv (solR ν k R₀ t) r + solR ν k R₀ t r / (r : ℂ) +
        Complex.I * (k : ℂ) * solZ ν k R₀ t r = 0
  /-- Radial momentum equation `R_t + i B R + p' = ν D_k R` on `(0, ∞) × (0, 1)`. -/
  sol_rad_mom : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ∀ t > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun s => solR ν k R₀ s r) t +
        Complex.I * (radBaseB k r : ℂ) * solR ν k R₀ t r +
        deriv (solP ν k R₀ t) r = ν * radDk k (solR ν k R₀ t) r
  /-- Axial momentum equation `Z_t + i B Z - 2 r R + i k p = ν Δ_k Z` on `(0, ∞) × (0, 1)`. -/
  sol_ax_mom : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ∀ t > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun s => solZ ν k R₀ s r) t +
        Complex.I * (radBaseB k r : ℂ) * solZ ν k R₀ t r -
        ((2 * r : ℝ) : ℂ) * solR ν k R₀ t r +
        Complex.I * (k : ℂ) * solP ν k R₀ t r = ν * radLapZ k (solZ ν k R₀ t) r
  /-- Continuity on `[0, ∞)` and standard no-slip modal Stokes energy balance on `(0, ∞)`. -/
  sol_energy_cont : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ContinuousOn (fun s => modalHkSq (solR ν k R₀ s) (solZ ν k R₀ s)) (Set.Ici (0 : ℝ))
  sol_energy_hasDerivAt : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ∀ t > 0,
      HasDerivAt (fun s => modalHkSq (solR ν k R₀ s) (solZ ν k R₀ s))
        (2 * (∫ r in Set.Ioo (0 : ℝ) 1,
            (2 * r * (solR ν k R₀ t r * starRingEnd ℂ (solZ ν k R₀ t r)).re) * r) -
          2 * ν * (radVkSq k (solR ν k R₀ t) +
            radL2Sq (deriv (solZ ν k R₀ t)) + k ^ 2 * radL2Sq (solZ ν k R₀ t))) t
  /-- Spatial integrability of modal velocity and vorticity slices for `t ≥ 0`. -/
  sol_slice_integrable : ∀ {ν k : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore R₀ →
    ∀ t ≥ 0,
      IntegrableOn (fun r => ‖solR ν k R₀ t r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun r => ‖solZ ν k R₀ t r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun r => ‖deriv (solZ ν k R₀ t) r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun r => (‖deriv (solR ν k R₀ t) r‖ ^ 2 +
        (r⁻¹ ^ 2 + k ^ 2) * ‖solR ν k R₀ t r‖ ^ 2) * r) (Set.Ioo (0 : ℝ) 1)
  /-- Time integrability of modal dissipation on `[0, T]`. -/
  sol_time_integrable : ∀ {ν k T : ℝ} {R₀ : ℝ → ℂ}, 0 < ν → k ≠ 0 → 0 ≤ T → IsRadialCore R₀ →
    IntervalIntegrable (fun t => radVkSq k (solR ν k R₀ t) +
      radL2Sq (deriv (solZ ν k R₀ t)) + k ^ 2 * radL2Sq (solZ ν k R₀ t)) volume 0 T ∧
    IntervalIntegrable (fun t => radL2Sq (radDk k (solR ν k R₀ t))) volume 0 T
  /-- Auxiliary Dirichlet heat initial condition `P(0) = ψ` on `(0, 1)`. -/
  adjP_zero_time : ∀ {ν k : ℝ} {ψ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore ψ →
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, adjP ν k ψ 0 r = ψ r
  /-- Auxiliary Dirichlet heat zero datum produces zero solution. -/
  adjP_zero_data : ∀ {ν k : ℝ}, 0 < ν → k ≠ 0 →
    ∀ τ ≥ 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1, adjP ν k 0 τ r = 0
  /-- Joint smoothness of `P(τ, r)` on `[0, ∞) × (0, 1)` for `ψ ∈ C^∞_c(0, 1)`
  (since `ψ` vanishes near `r = 0, 1`, all Dirichlet heat compatibility conditions hold at `τ = 0`). -/
  adjP_smooth : ∀ {ν k : ℝ} {ψ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore ψ →
    ContDiffOn ℝ ∞ (Function.uncurry (adjP ν k ψ)) (Set.Ici (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)
  /-- Pointwise interior adjoint heat PDE `P_τ = ν D_k P - i B P` on `(0, ∞) × (0, 1)`. -/
  adjP_pde : ∀ {ν k : ℝ} {ψ : ℝ → ℂ}, 0 < ν → k ≠ 0 → IsRadialCore ψ →
    ∀ τ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun s => adjP ν k ψ s r) τ =
        ν * radDk k (adjP ν k ψ τ) r - Complex.I * (radBaseB k r : ℂ) * adjP ν k ψ τ r
  /-- Raw Dirichlet form identity for `P` tested against `φ(r) * conj (P(τ, r))`
  for any smooth bounded nonnegative real weight `φ` with bounded derivative. -/
  adjP_weighted_cont : ∀ {ν k : ℝ} {ψ : ℝ → ℂ} {φ : ℝ → ℝ},
    0 < ν → k ≠ 0 → IsRadialCore ψ →
    ContDiff ℝ ∞ φ → (∀ r, 0 ≤ φ r) →
    (∃ M, ∀ r ∈ Set.Ioo (0 : ℝ) 1, φ r ≤ M ∧ |deriv φ r| ≤ M) →
    ContinuousOn (fun s => ∫ r in Set.Ioo (0 : ℝ) 1, φ r * ‖adjP ν k ψ s r‖ ^ 2 * r)
      (Set.Ici (0 : ℝ))
  adjP_weighted_form : ∀ {ν k : ℝ} {ψ : ℝ → ℂ} {φ : ℝ → ℝ},
    0 < ν → k ≠ 0 → IsRadialCore ψ →
    ContDiff ℝ ∞ φ → (∀ r, 0 ≤ φ r) →
    (∃ M, ∀ r ∈ Set.Ioo (0 : ℝ) 1, φ r ≤ M ∧ |deriv φ r| ≤ M) →
    ∀ τ > 0,
      HasDerivAt (fun s => ∫ r in Set.Ioo (0 : ℝ) 1, φ r * ‖adjP ν k ψ s r‖ ^ 2 * r)
        (2 * ∫ r in Set.Ioo (0 : ℝ) 1,
          (-(ν : ℂ) * (deriv (adjP ν k ψ τ) r *
              deriv (fun y => (φ y : ℂ) * starRingEnd ℂ (adjP ν k ψ τ y)) r +
              (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * (φ r : ℂ) * ((‖adjP ν k ψ τ r‖ ^ 2 : ℝ) : ℂ)) -
            Complex.I * (radBaseB k r : ℂ) * (φ r : ℂ) *
              ((‖adjP ν k ψ τ r‖ ^ 2 : ℝ) : ℂ)).re * r) τ
  /-- Spatial and temporal integrability of weighted `P` and `P'` on `[0, T]`. -/
  adjP_weighted_integrable : ∀ {ν k T : ℝ} {ψ : ℝ → ℂ} {w : ℝ → ℝ},
    0 < ν → k ≠ 0 → 0 ≤ T → IsRadialCore ψ →
    ContDiff ℝ ∞ w → (∀ r, 0 < w r) →
    (∃ M, ∀ r ∈ Set.Ioo (0 : ℝ) 1, w r ≤ M ∧ |deriv w r| ≤ M) →
    (∀ τ ∈ Set.Icc (0 : ℝ) T,
      IntegrableOn (fun r => ‖(w r : ℂ) * adjP ν k ψ τ r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun r => (‖deriv (fun y => (w y : ℂ) * adjP ν k ψ τ y) r‖ ^ 2 +
        (r⁻¹ ^ 2 + k ^ 2) * ‖(w r : ℂ) * adjP ν k ψ τ r‖ ^ 2) * r) (Set.Ioo (0 : ℝ) 1)) ∧
    IntervalIntegrable (fun τ => radVkSq k (fun y => (w y : ℂ) * adjP ν k ψ τ y)) volume 0 T
  /-- Raw `L²_r` form testing of the forced error `e = P - P_approx` for any smooth
  approximation `P_approx` with uniform compact radial support `[δ, 1 - δ] ⊂ (0, 1)`
  and `P_approx 0 = ψ`. -/
  adjP_error_L2_cont : ∀ {ν k : ℝ} {ψ : ℝ → ℂ} {P_approx : ℝ → ℝ → ℂ},
    0 < ν → k ≠ 0 → IsRadialCore ψ →
    ContDiff ℝ ∞ (Function.uncurry P_approx) →
    (∃ δ > 0, δ < 1 / 2 ∧ ∀ τ ≥ 0, tsupport (P_approx τ) ⊆ Set.Icc δ (1 - δ)) →
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, P_approx 0 r = ψ r) →
    ContinuousOn (fun s => radL2Sq (fun r => adjP ν k ψ s r - P_approx s r)) (Set.Ici (0 : ℝ))
  adjP_error_L2_form : ∀ {ν k : ℝ} {ψ : ℝ → ℂ} {P_approx E : ℝ → ℝ → ℂ},
    0 < ν → k ≠ 0 → IsRadialCore ψ →
    ContDiff ℝ ∞ (Function.uncurry P_approx) →
    (∃ δ > 0, δ < 1 / 2 ∧ ∀ τ ≥ 0, tsupport (P_approx τ) ⊆ Set.Icc δ (1 - δ)) →
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, P_approx 0 r = ψ r) →
    (∀ τ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      E τ r = deriv (fun s => P_approx s r) τ - ν * radDk k (P_approx τ) r +
        Complex.I * (radBaseB k r : ℂ) * P_approx τ r) →
    ∀ τ > 0,
      let e := fun s r => adjP ν k ψ s r - P_approx s r
      IntegrableOn (fun r => ‖e τ r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun r => (‖deriv (e τ) r‖ ^ 2 +
        (r⁻¹ ^ 2 + k ^ 2) * ‖e τ r‖ ^ 2) * r) (Set.Ioo (0 : ℝ) 1) ∧
      HasDerivAt (fun s => radL2Sq (e s))
        (2 * ∫ r in Set.Ioo (0 : ℝ) 1,
          (-(ν : ℂ) * (((‖deriv (e τ) r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖e τ r‖ ^ 2 : ℝ)) : ℂ) -
            Complex.I * (radBaseB k r : ℂ) * ((‖e τ r‖ ^ 2 : ℝ) : ℂ) -
            E τ r * starRingEnd ℂ (e τ r)).re * r) τ
  /-- Raw `V_k` form testing of `e = P - P_approx` against `-D_k (conj e)`. -/
  adjP_error_Vk_cont : ∀ {ν k : ℝ} {ψ : ℝ → ℂ} {P_approx : ℝ → ℝ → ℂ},
    0 < ν → k ≠ 0 → IsRadialCore ψ →
    ContDiff ℝ ∞ (Function.uncurry P_approx) →
    (∃ δ > 0, δ < 1 / 2 ∧ ∀ τ ≥ 0, tsupport (P_approx τ) ⊆ Set.Icc δ (1 - δ)) →
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, P_approx 0 r = ψ r) →
    ContinuousOn (fun s => radVkSq k (fun r => adjP ν k ψ s r - P_approx s r)) (Set.Ici (0 : ℝ))
  adjP_error_Vk_form : ∀ {ν k : ℝ} {ψ : ℝ → ℂ} {P_approx E : ℝ → ℝ → ℂ},
    0 < ν → k ≠ 0 → IsRadialCore ψ →
    ContDiff ℝ ∞ (Function.uncurry P_approx) →
    (∃ δ > 0, δ < 1 / 2 ∧ ∀ τ ≥ 0, tsupport (P_approx τ) ⊆ Set.Icc δ (1 - δ)) →
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, P_approx 0 r = ψ r) →
    (∀ τ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      E τ r = deriv (fun s => P_approx s r) τ - ν * radDk k (P_approx τ) r +
        Complex.I * (radBaseB k r : ℂ) * P_approx τ r) →
    ∀ τ > 0,
      let e := fun s r => adjP ν k ψ s r - P_approx s r
      IntegrableOn (fun r => ‖radDk k (e τ) r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) ∧
      HasDerivAt (fun s => radVkSq k (e s))
        (2 * ∫ r in Set.Ioo (0 : ℝ) 1,
          (-(ν : ℂ) * ((‖radDk k (e τ) r‖ ^ 2 : ℝ) : ℂ) -
            (deriv (fun y => Complex.I * (radBaseB k y : ℂ) * e τ y) r *
                starRingEnd ℂ (deriv (e τ) r) +
              (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) *
                (Complex.I * (radBaseB k r : ℂ) * e τ r) * starRingEnd ℂ (e τ r)) -
            (deriv (E τ) r * starRingEnd ℂ (deriv (e τ) r) +
              (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * E τ r * starRingEnd ℂ (e τ r))).re * r) τ

/-- Operator norm `‖J_{ν,k,a,ψ}‖_{H_k*}` on the completion `H_k` of core data `C^∞_c(0, 1)`. -/
def modalOpNorm (ν k a : ℝ) (ψ : ℝ → ℂ) (F : ModalLinearFlow) : ℝ :=
  sSup {x : ℝ | ∃ R₀ : ℝ → ℂ, IsRadialCore R₀ ∧
    modalHk R₀ (modalZ k R₀) ≠ 0 ∧
    x = ‖radPair (F.solR ν k R₀ (a / ν ^ (1 / 3 : ℝ))) (radDk k ψ)‖ /
      modalHk R₀ (modalZ k R₀)}

/-! ## Section 3: Full 3D pipe fields, Fourier transform in `z`, and Corollary 1.2 interface -/

/-- Cartesian-to-radial component `u_r(x, z) = (x₁ u₁ + x₂ u₂) / r` (zero on the axis). -/
def radialComp (u : Space2 → ℝ → Space3) (x : Space2) (z : ℝ) : ℝ :=
  if rad2 x = 0 then 0 else (x 0 * u x z 0 + x 1 * u x z 1) / rad2 x

/-- Azimuthal (swirl) component `u_θ(x, z) = (-x₂ u₁ + x₁ u₂) / r` (zero on the axis). -/
def swirlComp (u : Space2 → ℝ → Space3) (x : Space2) (z : ℝ) : ℝ :=
  if rad2 x = 0 then 0 else (-x 1 * u x z 0 + x 0 * u x z 1) / rad2 x

/-- Unitary axial Fourier transform in `z`:
`axialFourier g k = (2π)^{-1/2} ∫_ℝ e^{-i k z} g(z) dz`. -/
def axialFourier (g : ℝ → ℂ) (k : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ∫ z : ℝ, Complex.exp (-(Complex.I * ((k * z : ℝ) : ℂ))) * g z

/-- Unitary axial inverse Fourier transform in `k`:
`axialInvFourier ĝ z = (2π)^{-1/2} ∫_ℝ e^{i k z} ĝ(k) dk`. -/
def axialInvFourier (g : ℝ → ℂ) (z : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ∫ k : ℝ, Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * g k

/-- Smooth `L`-periodic 3D pipe field. -/
def IsSmoothPeriodicPipeField (L : ℝ) (u : Space2 → ℝ → Space3) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry u) ∧ ∀ x z, u x (z + L) = u x z

/-- Smooth 3D infinite-pipe field. -/
def IsSmoothInfinitePipeField (u : Space2 → ℝ → Space3) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry u)

/-- Axisymmetric without swirl: `u_θ = 0`, and `u_r, u_z` depend only on `(r, z)`. -/
def IsAxisymmetricNoSwirl (u : Space2 → ℝ → Space3) : Prop :=
  (∀ x ∈ Disk, ∀ z : ℝ, swirlComp u x z = 0) ∧
  (∀ x y : Space2, x ∈ Disk → y ∈ Disk → rad2 x = rad2 y → ∀ z : ℝ,
    radialComp u x z = radialComp u y z ∧ u x z 2 = u y z 2)

/-- No-slip boundary condition `u|_{r = 1} = 0`. -/
def IsNoSlipPipe (u : Space2 → ℝ → Space3) : Prop :=
  ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → ∀ z : ℝ, u x z = 0

/-- Partial derivative along coordinate `i : Fin 2` on `Space2`. -/
def partial2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (f : Space2 → E) (x : Space2) : E :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- Incompressibility `∂₁ u₁ + ∂₂ u₂ + ∂_z u₃ = 0` on `𝔻 × ℝ`. -/
def IsDivFreePipe (u : Space2 → ℝ → Space3) : Prop :=
  ∀ x ∈ Disk, ∀ z : ℝ,
    partial2 0 (fun y => u y z 0) x + partial2 1 (fun y => u y z 1) x +
      deriv (fun s => u x s 2) z = 0

/-- Field supported on the two axial frequencies `± k` (i.e. `a(x) cos(k z) + b(x) sin(k z)`). -/
def SupportedOnPeriodicModes (k : ℝ) (u : Space2 → ℝ → Space3) : Prop :=
  ∃ (a b : Space2 → Space3), ∀ x z,
    u x z = Real.cos (k * z) • a x + Real.sin (k * z) • b x

/-- Infinite-pipe field whose axial Fourier transform vanishes outside `[k₀, k₁] ∪ [-k₁, -k₀]`. -/
def SupportedInFreqBand (k₀ k₁ : ℝ) (u : Space2 → ℝ → Space3) : Prop :=
  ∀ x ∈ Disk, ∀ k : ℝ, |k| ∉ Set.Icc k₀ k₁ → ∀ j : Fin 3,
    axialFourier (fun z => (u x z j : ℂ)) k = 0

/-- `L²` norm on the periodic pipe `𝔻 × (0, L)`. -/
def pipePeriodicL2Norm (L : ℝ) (u : Space2 → ℝ → Space3) : ℝ :=
  Real.sqrt (∫ x in Disk, ∫ z in Set.Ioo (0 : ℝ) L, ‖u x z‖ ^ 2)

/-- Radial-component `L²` norm on the periodic pipe `𝔻 × (0, L)`. -/
def pipePeriodicRadialL2Norm (L : ℝ) (u : Space2 → ℝ → Space3) : ℝ :=
  Real.sqrt (∫ x in Disk, ∫ z in Set.Ioo (0 : ℝ) L, |radialComp u x z| ^ 2)

/-- `L²` norm on the infinite pipe `𝔻 × ℝ`. -/
def pipeInfiniteL2Norm (u : Space2 → ℝ → Space3) : ℝ :=
  Real.sqrt (∫ x in Disk, ∫ z : ℝ, ‖u x z‖ ^ 2)

/-- Radial-component `L²` norm on the infinite pipe `𝔻 × ℝ`. -/
def pipeInfiniteRadialL2Norm (u : Space2 → ℝ → Space3) : ℝ :=
  Real.sqrt (∫ x in Disk, ∫ z : ℝ, |radialComp u x z| ^ 2)

/-- Real axisymmetric no-swirl periodic mode pair `2 Re(e^{i k z} (R(r) e_r + Z(r) e_z))`. -/
def realPeriodicMode (k : ℝ) (R Z : ℝ → ℂ) (x : Space2) (z : ℝ) : Space3 :=
  let r := rad2 x
  let ur : ℝ := if r = 0 then 0 else 2 * (Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * R r).re
  let uz : ℝ := 2 * (Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * Z r).re
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j =>
    match j with
    | ⟨0, _⟩ => if r = 0 then 0 else ur * (x 0 / r)
    | ⟨1, _⟩ => if r = 0 then 0 else ur * (x 1 / r)
    | ⟨2, _⟩ => uz

/-- Real axisymmetric no-swirl infinite-pipe wave packet formed by unitary inverse Fourier
transform of the reflected spectrum `φ(k) (R_k, Z_k)` on `k ∈ [k₀, k₁]`. -/
def realBandPacket (φ : ℝ → ℝ) (R Z : ℝ → ℝ → ℂ) (x : Space2) (z : ℝ) : Space3 :=
  let r := rad2 x
  let ur : ℝ :=
    if r = 0 then 0
    else Real.sqrt (2 / Real.pi) *
      (∫ k : ℝ, Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * ((φ k : ℂ) * R k r)).re
  let uz : ℝ :=
    Real.sqrt (2 / Real.pi) *
      (∫ k : ℝ, Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * ((φ k : ℂ) * Z k r)).re
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j =>
    match j with
    | ⟨0, _⟩ => if r = 0 then 0 else ur * (x 0 / r)
    | ⟨1, _⟩ => if r = 0 then 0 else ur * (x 1 / r)
    | ⟨2, _⟩ => uz

/-- Full 3D linearized pipe evolution `S_ν(t)` on the periodic and infinite pipe,
extending a `ModalLinearFlow` by axial translation invariance and axial Fourier-mode
decomposition for smooth uniformly supported radial families. -/
structure PipeLinearEvolution extends ModalLinearFlow where
  /-- Periodic-pipe linearized evolution `S_ν(t) u₀` for period `L > 0`. -/
  evolPeriodic : ℝ → ℝ → (Space2 → ℝ → Space3) → ℝ → (Space2 → ℝ → Space3)
  /-- Infinite-pipe linearized evolution `S_ν(t) u₀`. -/
  evolInfinite : ℝ → (Space2 → ℝ → Space3) → ℝ → (Space2 → ℝ → Space3)
  /-- Linearity of scaling on the periodic pipe. -/
  evolPeriodic_smul : ∀ (L ν c : ℝ) (u₀ : Space2 → ℝ → Space3) (t : ℝ) (x : Space2) (z : ℝ),
    evolPeriodic L ν (fun y s => c • u₀ y s) t x z = c • evolPeriodic L ν u₀ t x z
  /-- Linearity of scaling on the infinite pipe. -/
  evolInfinite_smul : ∀ (ν c : ℝ) (u₀ : Space2 → ℝ → Space3) (t : ℝ) (x : Space2) (z : ℝ),
    evolInfinite ν (fun y s => c • u₀ y s) t x z = c • evolInfinite ν u₀ t x z
  /-- Modal invariance on the periodic pipe: a real conjugate-mode datum evolves by the modal flow. -/
  evolPeriodic_mode : ∀ {L ν k : ℝ} {R₀ : ℝ → ℂ},
    0 < L → 0 < ν → k ≠ 0 → (∃ m : ℤ, k = (m : ℝ) * (2 * Real.pi / L)) → IsRadialCore R₀ →
    ∀ t ≥ 0, ∀ x ∈ Disk, ∀ z : ℝ,
      radialComp (evolPeriodic L ν (realPeriodicMode k R₀ (modalZ k R₀)) t) x z =
        if rad2 x = 0 then 0
        else 2 * (Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) *
          toModalLinearFlow.solR ν k R₀ t (rad2 x)).re
  /-- Joint continuity in `(k, r)` for smooth parameter families of uniformly compactly supported radial data. -/
  solR_band_continuous : ∀ {ν k₀ k₁ : ℝ} {R₀ : ℝ → ℝ → ℂ},
    0 < ν → 0 < k₀ → k₀ < k₁ →
    ContDiff ℝ ∞ (Function.uncurry R₀) →
    (∃ δ > 0, δ < 1 / 2 ∧ ∀ k ∈ Set.Icc k₀ k₁, tsupport (R₀ k) ⊆ Set.Icc δ (1 - δ)) →
    ∀ t ≥ 0,
      ContinuousOn (fun p : ℝ × ℝ => toModalLinearFlow.solR ν p.1 (R₀ p.1) t p.2)
        (Set.Icc k₀ k₁ ×ˢ Set.Ioo (0 : ℝ) 1)
  /-- Axial Fourier-mode decomposition on the infinite pipe for smooth compactly supported
  positive-frequency envelopes `φ ∈ C^∞_c(k₀, k₁)` and smooth uniformly supported radial
  families `R₀(k, r)` (reflecting translation invariance and modal uniqueness of `(1.1)`). -/
  evolInfinite_band : ∀ {ν k₀ k₁ : ℝ} {φ : ℝ → ℝ} {R₀ : ℝ → ℝ → ℂ},
    0 < ν → 0 < k₀ → k₀ < k₁ →
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo k₀ k₁ →
    ContDiff ℝ ∞ (Function.uncurry R₀) →
    (∃ δ > 0, δ < 1 / 2 ∧ ∀ k ∈ Set.Icc k₀ k₁, tsupport (R₀ k) ⊆ Set.Icc δ (1 - δ)) →
    ∀ t ≥ 0, ∀ x ∈ Disk, ∀ z : ℝ,
      radialComp (evolInfinite ν (realBandPacket φ R₀ (fun k => modalZ k (R₀ k))) t) x z =
        if rad2 x = 0 then 0
        else Real.sqrt (2 / Real.pi) *
          (∫ k : ℝ, Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) *
            ((φ k : ℂ) * toModalLinearFlow.solR ν k (R₀ k) t (rad2 x))).re

/-! ## Section 4: Axially independent nonlinear perturbation equations and Proposition 4.1 -/

/-- Squared `L²(𝔻)` norm on the unit disk. -/
def normL2DiskSq {E : Type*} [NormedAddCommGroup E] (f : Space2 → E) : ℝ :=
  ∫ x in Disk, ‖f x‖ ^ 2

/-- `L²(𝔻)` norm on the unit disk. -/
def normL2Disk {E : Type*} [NormedAddCommGroup E] (f : Space2 → E) : ℝ :=
  Real.sqrt (normL2DiskSq f)

/-- Squared gradient `L²(𝔻)` norm `∫_𝔻 (|∂₁ f|² + |∂₂ f|²) dx`. -/
def normGradL2DiskSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space2 → E) : ℝ :=
  ∫ x in Disk, (‖partial2 0 f x‖ ^ 2 + ‖partial2 1 f x‖ ^ 2)

/-- Variational first Dirichlet eigenvalue `λ₁(𝔻)` on the unit disk. -/
def lambda1Disk : ℝ :=
  sInf {q : ℝ | ∃ ψ : Space2 → ℝ,
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Disk ∧
    normL2DiskSq ψ ≠ 0 ∧ q = normGradL2DiskSq ψ / normL2DiskSq ψ}

/-- Squared `L²(𝔻 × (0, L))` norm of an axially independent 3D field `u : Space2 → Space3`. -/
def normL2PipeSq (L : ℝ) (u : Space2 → Space3) : ℝ := L * normL2DiskSq u

/-- `L²(𝔻 × (0, L))` norm of an axially independent 3D field. -/
def normL2Pipe (L : ℝ) (u : Space2 → Space3) : ℝ := Real.sqrt (normL2PipeSq L u)

/-- Squared `H^m(𝔻 × (0, L))` Sobolev norm of an axially independent field `u : Space2 → Space3`. -/
def normHmPipeSq (L : ℝ) (m : ℕ) (u : Space2 → Space3) : ℝ :=
  L * ∑ j ∈ Finset.range (m + 1), ∫ x in Disk, ‖iteratedFDeriv ℝ j u x‖ ^ 2

/-- `H^m(𝔻 × (0, L))` Sobolev norm of an axially independent field. -/
def normHmPipe (L : ℝ) (m : ℕ) (u : Space2 → Space3) : ℝ :=
  Real.sqrt (normHmPipeSq L m u)

/-- Transverse 2D component `(u₁, u₂)` of a 3D velocity vector. -/
def transVec (v : Space3) : Space2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i =>
    match i with
    | ⟨0, _⟩ => v 0
    | ⟨1, _⟩ => v 1

/-- Combine a 2D transverse vector `b` and axial scalar `w` into a 3D velocity `(b₁, b₂, w)`. -/
def mkSpace3 (b : Space2) (w : ℝ) : Space3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j =>
    match j with
    | ⟨0, _⟩ => b 0
    | ⟨1, _⟩ => b 1
    | ⟨2, _⟩ => w

/-- 2D divergence `∂₁ b₁ + ∂₂ b₂`. -/
def div2 (b : Space2 → Space2) (x : Space2) : ℝ :=
  partial2 0 (fun y => b y 0) x + partial2 1 (fun y => b y 1) x

/-- 2D scalar Laplacian `∂₁² f + ∂₂² f`. -/
def lap2 (f : Space2 → ℝ) (x : Space2) : ℝ :=
  partial2 0 (partial2 0 f) x + partial2 1 (partial2 1 f) x

/-- 2D directional derivative `(b · ∇) f = b₁ ∂₁ f + b₂ ∂₂ f`. -/
def advect2 (b : Space2 → Space2) (f : Space2 → ℝ) (x : Space2) : ℝ :=
  b x 0 * partial2 0 f x + b x 1 * partial2 1 f x

/-- A global strong axially independent solution `(u, p)` of the exact 3D nonlinear
Hagen--Poiseuille perturbation equations `(1.1) + (u · ∇) u` in a periodic pipe of period `L`
with homogeneous Dirichlet no-slip boundary condition `u|_{∂𝔻} = 0`.
Instantaneous parabolic smoothing yields spatial smoothness on `ClosedDisk` for all `t > 0`,
while the initial datum `u(0)` need only be in `L²(𝔻)` (strong data in the invariant class). -/
structure IsGlobalStrongAxIndepPertNS (L ν : ℝ) (u : ℝ → Space2 → Space3)
    (p : ℝ → Space2 → ℝ) : Prop where
  /-- Initial `L²(𝔻)` integrability of `u(0)`. -/
  init_L2 : IntegrableOn (fun x => ‖u 0 x‖ ^ 2) Disk
  /-- Instantaneous parabolic spatial smoothness on `ClosedDisk` for all `t > 0`. -/
  smooth_space : ∀ t > 0, ContDiffOn ℝ ∞ (u t) ClosedDisk
  /-- Divergence-free condition `∂₁ u₁ + ∂₂ u₂ = 0` in `𝔻` for `t > 0`. -/
  div_free : ∀ t > 0, ∀ x ∈ Disk, div2 (fun y => transVec (u t y)) x = 0
  /-- Homogeneous Dirichlet no-slip boundary condition `u|_{∂𝔻} = 0` for `t > 0`. -/
  no_slip : ∀ t > 0, ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → u t x = 0
  /-- Transverse nonlinear momentum equation `∂_t u_i + (u_⊥ · ∇) u_i + ∂_i p = ν Δ u_i`. -/
  trans_eq : ∀ t > 0, ∀ x ∈ Disk, ∀ i : Fin 2,
    deriv (fun s => u s x i.castSucc) t +
      advect2 (fun y => transVec (u t y)) (fun y => u t y i.castSucc) x +
      partial2 i (p t) x = ν * lap2 (fun y => u t y i.castSucc) x
  /-- Axial nonlinear momentum equation `∂_t u₃ + (u_⊥ · ∇) u₃ - 2 (x · u_⊥) = ν Δ u₃`. -/
  axial_eq : ∀ t > 0, ∀ x ∈ Disk,
    deriv (fun s => u s x 2) t +
      advect2 (fun y => transVec (u t y)) (fun y => u t y 2) x -
      2 * inner ℝ x (transVec (u t x)) = ν * lap2 (fun y => u t y 2) x
  /-- Continuity of disk `L²` energies on `[0, ∞)`. -/
  trans_energy_cont : ContinuousOn (fun s => normL2DiskSq (fun y => transVec (u s y))) (Set.Ici (0 : ℝ))
  axial_energy_cont : ContinuousOn (fun s => normL2DiskSq (fun y => u s y 2)) (Set.Ici (0 : ℝ))
  /-- Standard strong-solution transverse energy balance `d/dt ‖u_⊥‖² = -2 ν ‖∇ u_⊥‖²` on `(0, ∞)`. -/
  trans_energy : ∀ t > 0,
    HasDerivAt (fun s => normL2DiskSq (fun y => transVec (u s y)))
      (-2 * ν * normGradL2DiskSq (fun y => transVec (u t y))) t
  /-- Standard strong-solution axial energy balance
  `d/dt ‖u₃‖² = -2 ν ‖∇ u₃‖² + 4 ∫_𝔻 (x · u_⊥) u₃ dx` on `(0, ∞)`. -/
  axial_energy : ∀ t > 0,
    HasDerivAt (fun s => normL2DiskSq (fun y => u s y 2))
      (-2 * ν * normGradL2DiskSq (fun y => u t y 2) +
        4 * ∫ x in Disk, inner ℝ x (transVec (u t x)) * u t x 2) t

/-- Classical 2D Navier--Stokes global strong solution + linear parabolic streak regularity
on the unit disk `𝔻` with homogeneous Dirichlet boundary data (Section 4).
For `b₀ ∈ C^∞_c(𝔻)` and `w₀ = 0`, both `w₀` and `2 x · b₀` vanish near `∂𝔻`, so classical
linear parabolic theory gives `w` continuously differentiable in `τ` up to `τ = 0` with
continuous source/Laplacian on `[0, 1] × ClosedDisk`; the small-time limit `w(τ)/τ → 2 x · b₀`
in `L²(𝔻)` is then proved directly in `Proofs/NonlinearLiftUp.lean`. -/
structure AxiallyIndependentNSSystem where
  /-- Given smooth compactly supported divergence-free `b₀ : Space2 → Space2`, returns a global
  smooth strong solution `(b, w, π)` on `[0, ∞) × 𝔻` of the rescaled equations
  `b_τ + (b·∇)b - Δb + ∇π = 0`, `∇·b = 0`, `w_τ + (b·∇)w - Δw = 2 x·b`, `b(0) = b₀`, `w(0) = 0`. -/
  solve : ∀ (b₀ : Space2 → Space2),
    ContDiff ℝ ∞ b₀ → HasCompactSupport b₀ → tsupport b₀ ⊆ Disk →
    (∀ x ∈ Disk, div2 b₀ x = 0) →
    ∃ (b : ℝ → Space2 → Space2) (w : ℝ → Space2 → ℝ) (π : ℝ → Space2 → ℝ),
      (∀ τ > 0, ContDiffOn ℝ ∞ (b τ) ClosedDisk) ∧
      (∀ τ ≥ 0, ContDiffOn ℝ ∞ (w τ) ClosedDisk) ∧
      ContinuousOn (Function.uncurry b) (Set.Icc (0 : ℝ) 1 ×ˢ ClosedDisk) ∧
      ContinuousOn (fun q : ℝ × Space2 =>
        2 * inner ℝ q.2 (b q.1 q.2) - advect2 (b q.1) (w q.1) q.2 + lap2 (w q.1) q.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ ClosedDisk) ∧
      (∀ x ∈ Disk, ContinuousOn (fun s => w s x) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ x, b 0 x = b₀ x) ∧
      (∀ x, w 0 x = 0) ∧
      (∀ τ > 0, ∀ x ∈ Disk, div2 (b τ) x = 0) ∧
      (∀ τ > 0, ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → b τ x = 0 ∧ w τ x = 0) ∧
      (∀ τ > 0, ∀ x ∈ Disk, ∀ i : Fin 2,
        deriv (fun s => b s x i) τ + advect2 (b τ) (fun y => b τ y i) x -
          lap2 (fun y => b τ y i) x + partial2 i (π τ) x = 0) ∧
      (∀ τ > 0, ∀ x ∈ Disk,
        HasDerivAt (fun s => w s x)
          (2 * inner ℝ x (b τ x) - advect2 (b τ) (w τ) x + lap2 (w τ) x) τ) ∧
      ContinuousOn (fun s => normL2DiskSq (b s)) (Set.Ici (0 : ℝ)) ∧
      ContinuousOn (fun s => normL2DiskSq (w s)) (Set.Ici (0 : ℝ)) ∧
      (∀ τ > 0, HasDerivAt (fun s => normL2DiskSq (b s)) (-2 * normGradL2DiskSq (b τ)) τ) ∧
      (∀ τ > 0, HasDerivAt (fun s => normL2DiskSq (w s))
        (-2 * normGradL2DiskSq (w τ) + 4 * ∫ x in Disk, inner ℝ x (b τ x) * w τ x) τ)

end PipeRadialGrowth
