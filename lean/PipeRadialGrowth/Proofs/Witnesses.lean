-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipeRadialGrowth.Defs.Core
public import PipeRadialGrowth.Proofs.RadialCore
public import PipeRadialGrowth.Proofs.DiskPoincare
public import PipeRadialGrowth.Proofs.NonlinearLiftUp

/-!
# Compiled non-vacuous witnesses for concrete constructions

Verifies that our concrete test profiles, base-flow derivatives, damping factors,
disk Poincaré constant, and nonradial lift-up roll data are nontrivial and satisfy
the regularity and positivity hypotheses used in the main theorems.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PipeRadialGrowth

open MeasureTheory Set
open scoped ContDiff

/-- Concrete radial core bump `coreBumpC` is smooth, compactly supported in `(0, 1)`, and nonzero. -/
theorem witness_coreBumpC :
    IsRadialCore coreBumpC ∧ coreBumpC (1 / 2) ≠ 0 := by
  refine ⟨coreBumpC_isRadialCore, ?_⟩
  unfold coreBumpC
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt coreBump_pos_half)

/-- Base flow shear derivative `radBaseB' k r = -2 k r` is nonzero on `(0, 1)` for `k ≠ 0`. -/
theorem witness_radBaseB'_ne_zero {k r : ℝ} (hk : k ≠ 0) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    radBaseB' k r ≠ 0 := by
  unfold radBaseB'
  exact mul_ne_zero (mul_ne_zero (by norm_num) hk) (ne_of_gt hr.1)

/-- Diffusive Orr damping factor `expFactor k a r` is strictly positive everywhere. -/
theorem witness_expFactor_pos (k a r : ℝ) : 0 < expFactor k a r :=
  Real.exp_pos _

/-- The first Dirichlet eigenvalue constant `lambda1Disk` on the unit disk is strictly positive. -/
theorem witness_lambda1Disk_pos : 0 < lambda1Disk :=
  lambda1Disk_pos

/-- Concrete nonradial roll datum `liftRollB0` satisfies all hypotheses of `AxiallyIndependentNSSystem.solve`:
smooth, divergence-free, compactly supported in `𝔻`, and with strictly positive `L²` norm of `2 x · b₀`. -/
theorem witness_liftRollB0 :
    ContDiff ℝ ∞ liftRollB0 ∧
    (∀ x ∈ Disk, div2 liftRollB0 x = 0) ∧
    tsupport liftRollB0 ⊆ Disk ∧
    0 < normL2Disk (fun x => 2 * inner ℝ x (liftRollB0 x)) :=
  ⟨liftRollB0_contDiff, liftRollB0_div_free, liftRollB0_tsupport, liftRollB0_source_pos⟩

end PipeRadialGrowth
