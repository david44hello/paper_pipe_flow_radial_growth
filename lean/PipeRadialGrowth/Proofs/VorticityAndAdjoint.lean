-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipeRadialGrowth.Defs.Core
public import PipeRadialGrowth.Proofs.RadialCore
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Section 2: Modal vorticity equation `(2.1)`, linear energy bound `(2.2)`, and Lemma 2.1
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PipeRadialGrowth

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

private lemma va_cast_deriv {f : ℝ → ℝ} {x y : ℝ} (hf : HasDerivAt f y x) :
    HasDerivAt (fun s => (f s : ℂ)) (y : ℂ) x := by
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma va_radial_smooth {f : ℝ → ℝ → ℂ} {t r : ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1))
    (ht : 0 < t) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (f t) r := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (t, r) :=
    hf.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨ht, hr⟩)
  exact h.comp r (show ContDiffAt ℝ ∞ (fun x : ℝ => (t, x)) r from
    contDiffAt_const.prodMk contDiffAt_id)

private lemma va_time_smooth {f : ℝ → ℝ → ℂ} {t r : ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1))
    (ht : 0 < t) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun s => f s r) t := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (t, r) :=
    hf.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨ht, hr⟩)
  exact h.comp t (show ContDiffAt ℝ ∞ (fun x : ℝ => (x, r)) t from
    contDiffAt_id.prodMk contDiffAt_const)

private lemma va_smooth_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {r : ℝ}
    (hf : ContDiffAt ℝ ∞ f r) : ContDiffAt ℝ ∞ (deriv f) r := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) r :=
    hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp r h

private lemma va_smooth_deriv_global {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  exact va_smooth_deriv hf.contDiffAt

private lemma va_has_deriv {f : ℝ → ℂ} {r : ℝ}
    (hf : ContDiffAt ℝ ∞ f r) : HasDerivAt f (deriv f r) r :=
  (hf.differentiableAt (by simp)).hasDerivAt

private lemma va_mixed {f : ℝ → ℝ → ℂ} {t r : ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1))
    (ht : 0 < t) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => deriv (fun s => f s x) t)
      (deriv (fun s => deriv (f s) r) t) r ∧
    DifferentiableAt ℝ (fun s => deriv (f s) r) t := by
  let g := Function.uncurry f
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have hg : ContDiffAt ℝ ∞ g (t, r) :=
    hf.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨ht, hr⟩)
  have hg' : ContDiffAt ℝ ∞ (fderiv ℝ g) (t, r) :=
    hg.fderiv_right (by simp)
  have hd := (hg'.differentiableAt (by simp)).hasFDerivAt
  have h₁ : (fun x => deriv (fun s => f s x) t) =ᶠ[𝓝 r]
      (fun x => fderiv ℝ g (t, x) e₁) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    have h : ContDiffAt ℝ ∞ g (t, x) :=
      hf.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨ht, hx⟩)
    have hh : HasDerivAt (fun s : ℝ => (s, x)) e₁ t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hh).deriv
  have h₂ : (fun s => deriv (f s) r) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ g (s, r) e₂) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have h : ContDiffAt ℝ ∞ g (s, r) :=
      hf.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨hs, hr⟩)
    have hh : HasDerivAt (fun x : ℝ => (s, x)) e₂ r :=
      (hasDerivAt_const r s).prodMk (hasDerivAt_id' r)
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hh).deriv
  have hpath₁ : HasDerivAt (fun x : ℝ => (t, x)) e₂ r :=
    (hasDerivAt_const r t).prodMk (hasDerivAt_id' r)
  have hpath₂ : HasDerivAt (fun s : ℝ => (s, r)) e₁ t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
  have hA : HasDerivAt (fun x => fderiv ℝ g (t, x) e₁)
      (fderiv ℝ (fderiv ℝ g) (t, r) e₂ e₁) r :=
    (ContinuousLinearMap.apply ℝ ℂ e₁).hasFDerivAt.comp_hasDerivAt r
      (hd.comp_hasDerivAt r hpath₁)
  have hB : HasDerivAt (fun s => fderiv ℝ g (s, r) e₂)
      (fderiv ℝ (fderiv ℝ g) (t, r) e₁ e₂) t :=
    (ContinuousLinearMap.apply ℝ ℂ e₂).hasFDerivAt.comp_hasDerivAt t
      (hd.comp_hasDerivAt t hpath₂)
  have hA' := hA.congr_of_eventuallyEq h₁
  have hB' := hB.congr_of_eventuallyEq h₂
  have hsym : fderiv ℝ (fderiv ℝ g) (t, r) e₂ e₁ =
      fderiv ℝ (fderiv ℝ g) (t, r) e₁ e₂ := by
    exact hg.isSymmSndFDerivAt (by norm_num) e₂ e₁
  exact ⟨by rw [hB'.deriv, ← hsym]; exact hA', hB'.differentiableAt⟩

private lemma va_inv_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ))
      (-((r⁻¹ : ℝ) : ℂ) ^ 2) r := by
  have h : HasDerivAt (fun x : ℝ => x⁻¹) (-(r⁻¹ ^ 2)) r := by
    convert (hasDerivAt_id' r).inv hr.ne' using 1
    simp [div_eq_mul_inv, inv_pow]
  simpa using va_cast_deriv h

private lemma va_Dk_congr {f g : ℝ → ℂ} {r k : ℝ}
    (h : f =ᶠ[𝓝 r] g) : radDk k f r = radDk k g r := by
  unfold radDk
  rw [h.deriv.deriv_eq, h.deriv_eq, h.eq_of_nhds]

private lemma va_vorticity_identity {R Z : ℝ → ℂ} {k r : ℝ}
    (hR : ContDiffAt ℝ ∞ R r) (hZ : ContDiffAt ℝ ∞ Z r)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hdiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv R x + R x / (x : ℂ) + Complex.I * (k : ℂ) * Z x = 0) :
    radDk k R r = Complex.I * (k : ℂ) *
      (Complex.I * (k : ℂ) * R r - deriv Z r) := by
  have heq : (fun x => deriv R x + ((x⁻¹ : ℝ) : ℂ) * R x +
      Complex.I * (k : ℂ) * Z x) =ᶠ[𝓝 r] (fun _ => (0 : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    simpa [div_eq_mul_inv, mul_comm] using hdiv x hx
  have hd := ((va_has_deriv (va_smooth_deriv hR)).add
    ((va_inv_deriv hr.1).mul (va_has_deriv hR))).add
      ((va_has_deriv hZ).const_mul (Complex.I * (k : ℂ)))
  have hzero := hd.deriv.symm.trans
    (heq.deriv_eq.trans (hasDerivAt_const r (0 : ℂ)).deriv)
  unfold radDk
  push_cast at hzero ⊢
  linear_combination hzero - (k : ℂ) ^ 2 * R r * Complex.I_sq

private lemma va_lap_deriv {f : ℝ → ℂ} {k r : ℝ}
    (hf : ContDiffAt ℝ ∞ f r) (hr : 0 < r) :
    HasDerivAt (radLapZ k f) (radDk k (deriv f) r) r := by
  have h₁ := va_smooth_deriv hf
  have h₂ := va_smooth_deriv h₁
  have h := ((va_has_deriv h₂).add
    ((va_inv_deriv hr).mul (va_has_deriv h₁))).sub
      ((va_has_deriv hf).const_mul ((k ^ 2 : ℝ) : ℂ))
  convert h using 1
  · rfl
  · unfold radDk
    push_cast
    ring

private lemma va_Dk_linear {f g : ℝ → ℂ} {r k : ℝ} (a : ℂ)
    (hf : ∀ᶠ x in 𝓝 r, ContDiffAt ℝ ∞ f x)
    (hg : ∀ᶠ x in 𝓝 r, ContDiffAt ℝ ∞ g x) :
    radDk k (fun x => a * (a * f x - g x)) r =
      a * (a * radDk k f r - radDk k g r) := by
  have he : deriv (fun x => a * (a * f x - g x)) =ᶠ[𝓝 r]
      (fun x => a * (a * deriv f x - deriv g x)) := by
    filter_upwards [hf, hg] with x hfx hgx
    exact ((((va_has_deriv hfx).const_mul a).sub
      (va_has_deriv hgx)).const_mul a).deriv
  have h₂ := ((((va_has_deriv (va_smooth_deriv hf.self_of_nhds)).const_mul a).sub
    (va_has_deriv (va_smooth_deriv hg.self_of_nhds))).const_mul a).deriv
  simp only [Pi.sub_apply] at h₂
  unfold radDk
  rw [he.deriv_eq, h₂, he.eq_of_nhds]
  ring

private lemma va_B_deriv (k r : ℝ) :
    HasDerivAt (fun x => (radBaseB k x : ℂ))
      ((-2 * k * r : ℝ) : ℂ) r := by
  apply va_cast_deriv
  unfold radBaseB radBaseV
  convert ((hasDerivAt_const r (1 : ℝ)).sub
    ((hasDerivAt_id' r).pow 2)).const_mul k using 1
  norm_num; ring

private lemma va_twice_deriv (r : ℝ) :
    HasDerivAt (fun x : ℝ => ((2 * x : ℝ) : ℂ)) (2 : ℂ) r := by
  simpa using va_cast_deriv ((hasDerivAt_id' r).const_mul (2 : ℝ))

private lemma va_axial_deriv (F : ModalLinearFlow)
    {ν k : ℝ} {R₀ : ℝ → ℂ} (hν : 0 < ν) (hk : k ≠ 0) (hR₀ : IsRadialCore R₀)
    {t r : ℝ} (ht : 0 < t) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let R := F.solR ν k R₀
    let Z := F.solZ ν k R₀
    let p := F.solP ν k R₀
    deriv (fun s => deriv (Z s) r) t +
      (Complex.I * ((-2 * k * r : ℝ) : ℂ) * Z t r +
       Complex.I * (radBaseB k r : ℂ) * deriv (Z t) r) -
      (2 * R t r + ((2 * r : ℝ) : ℂ) * deriv (R t) r) +
      Complex.I * (k : ℂ) * deriv (p t) r =
        (ν : ℂ) * radDk k (deriv (Z t)) r := by
  let R := F.solR ν k R₀
  let Z := F.solZ ν k R₀
  let p := F.solP ν k R₀
  have hR := va_radial_smooth (F.solR_smooth hν hk hR₀) ht hr
  have hZ := va_radial_smooth (F.solZ_smooth hν hk hR₀) ht hr
  have hp := va_radial_smooth (F.solP_smooth hν hk hR₀) ht hr
  have hm := (va_mixed (F.solZ_smooth hν hk hR₀) ht hr).1
  have he : (fun x => deriv (fun s => Z s x) t +
      Complex.I * (radBaseB k x : ℂ) * Z t x -
      ((2 * x : ℝ) : ℂ) * R t x +
      Complex.I * (k : ℂ) * p t x) =ᶠ[𝓝 r]
      (fun x => (ν : ℂ) * radLapZ k (Z t) x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact F.sol_ax_mom hν hk hR₀ t ht x hx
  have hl := ((hm.add (((va_B_deriv k r).const_mul Complex.I).mul
    (va_has_deriv hZ))).sub ((va_twice_deriv r).mul (va_has_deriv hR))).add
      ((va_has_deriv hp).const_mul (Complex.I * (k : ℂ)))
  have hrhs := (va_lap_deriv (k := k) hZ hr.1).const_mul (ν : ℂ)
  exact hl.deriv.symm.trans (he.deriv_eq.trans hrhs.deriv)

/-- Algebraic vorticity identity `q = D_k R = i k (i k R - Z')` and equation `(2.1)`:
`q_t = ν D_k q - i B q` on `(0, ∞) × (0, 1)`, derived from the modal momentum equations. -/
theorem sol_vorticity_eq (F : ModalLinearFlow)
    {ν k : ℝ} {R₀ : ℝ → ℂ} (hν : 0 < ν) (hk : k ≠ 0) (hR₀ : IsRadialCore R₀)
    {t r : ℝ} (ht : 0 < t) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    radDk k (F.solR ν k R₀ t) r =
      Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * F.solR ν k R₀ t r -
        deriv (F.solZ ν k R₀ t) r) ∧
    deriv (fun s => radDk k (F.solR ν k R₀ s) r) t =
      (ν : ℂ) * radDk k (radDk k (F.solR ν k R₀ t)) r -
        Complex.I * (radBaseB k r : ℂ) * radDk k (F.solR ν k R₀ t) r := by
  let R := F.solR ν k R₀
  let Z := F.solZ ν k R₀
  let A := Complex.I * (k : ℂ)
  have hR := F.solR_smooth hν hk hR₀
  have hZ := F.solZ_smooth hν hk hR₀
  have hq : ∀ s > 0, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      radDk k (R s) x = A * (A * R s x - deriv (Z s) x) := by
    intro s hs x hx
    exact va_vorticity_identity (va_radial_smooth hR hs hx)
      (va_radial_smooth hZ hs hx) hx (F.sol_div_free hν hk hR₀ s hs)
  refine ⟨hq t ht r hr, ?_⟩
  have hqt : (fun s => radDk k (R s) r) =ᶠ[𝓝 t]
      (fun s => A * (A * R s r - deriv (Z s) r)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hq s hs r hr
  have hqr : radDk k (R t) =ᶠ[𝓝 r]
      (fun x => A * (A * R t x - deriv (Z t) x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact hq t ht x hx
  have hrt : HasDerivAt (fun s => R s r) (deriv (fun s => R s r) t) t :=
    va_has_deriv (va_time_smooth hR ht hr)
  have hzt : DifferentiableAt ℝ (fun s => deriv (Z s) r) t :=
    (va_mixed hZ ht hr).2
  have htime := (((hrt.const_mul A).sub hzt.hasDerivAt).const_mul A).deriv
  have hrR : ∀ᶠ x in 𝓝 r, ContDiffAt ℝ ∞ (R t) x := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact va_radial_smooth hR ht hx
  have hrZ : ∀ᶠ x in 𝓝 r, ContDiffAt ℝ ∞ (deriv (Z t)) x := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact va_smooth_deriv (va_radial_smooth hZ ht hx)
  have hspace := (va_Dk_congr (k := k) hqr).trans
    (va_Dk_linear (k := k) A hrR hrZ)
  have hrad := F.sol_rad_mom hν hk hR₀ t ht r hr
  have hax := va_axial_deriv F hν hk hR₀ ht hr
  have hdiv := congrArg (fun z : ℂ => z * (r : ℂ))
    (F.sol_div_free hν hk hR₀ t ht r hr)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  simp only [add_mul, div_mul_cancel₀ _ hr0, zero_mul] at hdiv
  simp only [Pi.sub_apply] at htime
  change deriv (fun s => radDk k (R s) r) t =
    (ν : ℂ) * radDk k (radDk k (R t)) r -
    Complex.I * (radBaseB k r : ℂ) * radDk k (R t) r
  rw [hqt.deriv_eq, htime, hq t ht r hr, hspace]
  dsimp only [R, Z, A] at hax ⊢
  push_cast at hax
  linear_combination
    (Complex.I * (k : ℂ)) ^ 2 * hrad -
    (Complex.I * (k : ℂ)) * hax -
    2 * (Complex.I * (k : ℂ)) * hdiv

private lemma va_L_nonneg (f : ℝ → ℂ) : 0 ≤ radL2Sq f := by
  unfold radL2Sq
  exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo
    (fun r hr => mul_nonneg (sq_nonneg _) hr.1.le))

private lemma va_V_nonneg (k : ℝ) (f : ℝ → ℂ) : 0 ≤ radVkSq k f := by
  unfold radVkSq
  apply integral_nonneg_of_ae
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro r hr
  exact mul_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))) hr.1.le

private lemma va_H_nonneg (f g : ℝ → ℂ) : 0 ≤ modalHkSq f g :=
  add_nonneg (va_L_nonneg f) (va_L_nonneg g)

private lemma va_L_congr {f g : ℝ → ℂ}
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, f r = g r) :
    radL2Sq f = radL2Sq g := by
  unfold radL2Sq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [h r hr]

private lemma va_integral_upper {f g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1))
    (hf : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f r)
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, f r ≤ g r) :
    (∫ r in Set.Ioo (0 : ℝ) 1, f r) ≤ ∫ r in Set.Ioo (0 : ℝ) 1, g r := by
  by_cases hi : IntegrableOn f (Set.Ioo (0 : ℝ) 1)
  · exact integral_mono_ae hi hg (ae_restrict_of_forall_mem measurableSet_Ioo h)
  · rw [integral_undef hi]
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun r hr => (hf r hr).trans (h r hr)))

private lemma va_cross_estimate {R Z : ℝ → ℂ}
    (hR : IntegrableOn (fun r => ‖R r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1))
    (hZ : IntegrableOn (fun r => ‖Z r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1)) :
    |∫ r in Set.Ioo (0 : ℝ) 1,
      (2 * r * (R r * starRingEnd ℂ (Z r)).re) * r| ≤ modalHkSq R Z := by
  let f := fun r : ℝ => (2 * r * (R r * starRingEnd ℂ (Z r)).re) * r
  have hi : IntegrableOn (fun r => ‖R r‖ ^ 2 * r + ‖Z r‖ ^ 2 * r)
      (Set.Ioo (0 : ℝ) 1) := hR.add hZ
  have hp : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖f r‖ ≤ ‖R r‖ ^ 2 * r + ‖Z r‖ ^ 2 * r := by
    intro r hr
    have hz : |(R r * starRingEnd ℂ (Z r)).re| ≤ ‖R r‖ * ‖Z r‖ := by
      simpa [norm_mul] using
        Complex.abs_re_le_norm (R r * starRingEnd ℂ (Z r))
    have h1 : 2 * r * |(R r * starRingEnd ℂ (Z r)).re| ≤
        2 * (‖R r‖ * ‖Z r‖) := by
      calc
        _ ≤ 2 * r * (‖R r‖ * ‖Z r‖) :=
          mul_le_mul_of_nonneg_left hz (by linarith [hr.1])
        _ ≤ 2 * 1 * (‖R r‖ * ‖Z r‖) :=
          mul_le_mul_of_nonneg_right (by linarith [hr.2]) (by positivity)
        _ = _ := by ring
    have h2 : 2 * r * |(R r * starRingEnd ℂ (Z r)).re| ≤
        ‖R r‖ ^ 2 + ‖Z r‖ ^ 2 := by
      nlinarith [sq_nonneg (‖R r‖ - ‖Z r‖)]
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr.1,
      abs_of_pos (show 0 < 2 * r by linarith [hr.1]), ← add_mul]
    exact mul_le_mul_of_nonneg_right h2 hr.1.le
  change |∫ r in Set.Ioo (0 : ℝ) 1, f r| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  unfold modalHkSq radL2Sq
  rw [← integral_add hR hZ]
  exact va_integral_upper hi (fun _ _ => norm_nonneg _) hp

private lemma va_time_mono {T : ℝ} {f g : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) T, f t ≤ g t) :
    (∫ t in (0 : ℝ)..T, f t) ≤ ∫ t in (0 : ℝ)..T, g t := by
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  have hf' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hf
  have hg' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hg
  apply integral_mono_ae hf' hg'
  rw [← Measure.restrict_congr_set
    (show Set.Ioo (0 : ℝ) T =ᵐ[volume] Set.Ioc 0 T from Ioo_ae_eq_Ioc)]
  exact ae_restrict_of_forall_mem measurableSet_Ioo h

private lemma va_deriv_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} {f : ℝ → E} {g : ℝ → ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖deriv f t‖ ≤ g t) :
    IntervalIntegrable (deriv f) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hg ⊢
  apply Integrable.mono' hg (measurable_deriv f).aestronglyMeasurable
  rw [← Measure.restrict_congr_set
    (show Set.Ioo (0 : ℝ) T =ᵐ[volume] Set.Ioc 0 T from Ioo_ae_eq_Ioc)]
  exact ae_restrict_of_forall_mem measurableSet_Ioo h

private lemma va_growth {E D : ℝ → ℝ} {b T : ℝ}
    (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hE : ContinuousOn E (Set.Icc (0 : ℝ) T))
    (hEn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ E t)
    (hD : IntervalIntegrable D volume 0 T)
    (hDn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ D t)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ v : ℝ,
      HasDerivAt E v t ∧ |v + D t| ≤ b * E t) :
    E T + (∫ t in (0 : ℝ)..T, D t) ≤ Real.exp (b * T) * E 0 := by
  let H := fun t : ℝ => Real.exp (b * (T - t)) * (-E t)
  have hc : ContinuousOn H (Set.Icc (0 : ℝ) T) := by
    exact (show Continuous (fun t : ℝ => Real.exp (b * (T - t))) by
      fun_prop).continuousOn.mul hE.neg
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ H t ∧ D t ≤ deriv H t ∧
        ‖deriv H t‖ ≤ Real.exp (b * T) * (2 * b * E t + D t) := by
    intro t ht
    obtain ⟨v, hv, hbound⟩ := hd t ht
    have he := (((hasDerivAt_const t T).sub
      (hasDerivAt_id' t)).const_mul b).exp
    have hh : HasDerivAt H
        (Real.exp (b * (T - t)) * (b * E t - v)) t := by
      convert he.mul hv.neg using 1
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring
    have hD0 := hDn t ⟨ht.1.le, ht.2.le⟩
    have hE0 := hEn t ⟨ht.1.le, ht.2.le⟩
    have hlow : D t ≤ b * E t - v := by
      linarith [(abs_le.mp hbound).2]
    have hupp : b * E t - v ≤ 2 * b * E t + D t := by
      linarith [(abs_le.mp hbound).1]
    have hexp₁ : 1 ≤ Real.exp (b * (T - t)) :=
      Real.one_le_exp (mul_nonneg hb (sub_nonneg.mpr ht.2.le))
    have hexp₂ : Real.exp (b * (T - t)) ≤ Real.exp (b * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_self _ ht.1.le) hb)
    have hpos : 0 ≤ b * E t - v := hD0.trans hlow
    refine ⟨hh.differentiableAt, ?_, ?_⟩
    · rw [hh.deriv]
      exact hlow.trans (le_mul_of_one_le_left hpos hexp₁)
    · rw [hh.deriv, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos)]
      exact mul_le_mul hexp₂ hupp hpos (Real.exp_pos _).le
  have hiE : IntervalIntegrable E volume 0 T :=
    hE.intervalIntegrable_of_Icc hT
  have hi : IntervalIntegrable
      (fun t => Real.exp (b * T) * (2 * b * E t + D t)) volume 0 T :=
    ((hiE.const_mul (2 * b)).add hD).const_mul _
  have hiH : IntervalIntegrable (deriv H) volume 0 T :=
    va_deriv_integrable hT hi (fun t ht => (hpoint t ht).2.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc
    (fun t ht => (hpoint t ht).1.hasDerivAt) hiH
  have hh := va_time_mono hT hD hiH (fun t ht => (hpoint t ht).2.1)
  rw [hFTC] at hh
  simp only [H, sub_self, sub_zero, mul_zero, Real.exp_zero, one_mul] at hh
  linarith

private def va_diss (k : ℝ) (R Z : ℝ → ℂ) : ℝ :=
  radVkSq k R + radL2Sq (deriv Z) + k ^ 2 * radL2Sq Z

private lemma va_diss_nonneg (k : ℝ) (R Z : ℝ → ℂ) :
    0 ≤ va_diss k R Z :=
  add_nonneg (add_nonneg (va_V_nonneg k R) (va_L_nonneg (deriv Z)))
    (mul_nonneg (sq_nonneg _) (va_L_nonneg Z))

private lemma va_q_point {k : ℝ} {R Z q : ℂ}
    (hq : q = Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * R - Z)) :
    ‖q‖ ^ 2 ≤ 2 * k ^ 2 * (k ^ 2 * ‖R‖ ^ 2 + ‖Z‖ ^ 2) := by
  have hn := norm_sub_le (Complex.I * (k : ℂ) * R) Z
  have hs : ‖Complex.I * (k : ℂ) * R - Z‖ ^ 2 ≤
      2 * (‖Complex.I * (k : ℂ) * R‖ ^ 2 + ‖Z‖ ^ 2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖Complex.I * (k : ℂ) * R‖ - ‖Z‖)]
  rw [hq, norm_mul, mul_pow]
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    one_mul, mul_pow, sq_abs] at hs ⊢
  calc
    _ ≤ k ^ 2 * (2 * (k ^ 2 * ‖R‖ ^ 2 + ‖Z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by ring

private lemma va_q_slice (F : ModalLinearFlow)
    {ν k : ℝ} {R₀ : ℝ → ℂ} (hν : 0 < ν) (hk : k ≠ 0) (hR₀ : IsRadialCore R₀)
    {t : ℝ} (ht : 0 < t) :
    let R := F.solR ν k R₀ t
    let Z := F.solZ ν k R₀ t
    IntegrableOn (fun r => ‖radDk k R r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) ∧
    radL2Sq (radDk k R) ≤ 2 * k ^ 2 * va_diss k R Z := by
  let R := F.solR ν k R₀ t
  let Z := F.solZ ν k R₀ t
  let V := fun r : ℝ =>
    (‖deriv R r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖R r‖ ^ 2) * r
  let L := fun r : ℝ => ‖deriv Z r‖ ^ 2 * r
  let Q := fun r : ℝ => ‖radDk k R r‖ ^ 2 * r
  obtain ⟨_, _, hiL, hiV⟩ := F.sol_slice_integrable hν hk hR₀ t ht.le
  have hi : IntegrableOn (fun r => 2 * k ^ 2 * (V r + L r))
      (Set.Ioo (0 : ℝ) 1) := (hiV.add hiL).const_mul _
  have hp : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Q r ≤ 2 * k ^ 2 * (V r + L r) := by
    intro r hr
    have hq := va_q_point (sol_vorticity_eq F hν hk hR₀ ht hr).1
    have hv : k ^ 2 * ‖R r‖ ^ 2 + ‖deriv Z r‖ ^ 2 ≤
        ‖deriv R r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖R r‖ ^ 2 +
          ‖deriv Z r‖ ^ 2 := by
      nlinarith [sq_nonneg (‖deriv R r‖),
        mul_nonneg (sq_nonneg r⁻¹) (sq_nonneg ‖R r‖)]
    unfold Q V L
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hq.trans (mul_le_mul_of_nonneg_left hv (by positivity))) hr.1.le
  have hc : ContinuousOn Q (Set.Ioo (0 : ℝ) 1) := by
    intro r hr
    have hR : ContDiffAt ℝ ∞ R r :=
      va_radial_smooth (F.solR_smooth hν hk hR₀) ht hr
    have hR' := va_smooth_deriv hR
    have hR'' := va_smooth_deriv hR'
    have hc₀ := hR.continuousAt
    have hc₁ := hR'.continuousAt
    have hc₂ := hR''.continuousAt
    have hr0 := hr.1.ne'
    unfold Q radDk
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hiQ : IntegrableOn Q (Set.Ioo (0 : ℝ) 1) := by
    apply Integrable.mono' hi (hc.aestronglyMeasurable measurableSet_Ioo)
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Q r from
      mul_nonneg (sq_nonneg _) hr.1.le)]
    exact hp r hr
  refine ⟨hiQ, ?_⟩
  have hbound := integral_mono_ae hiQ hi
    (ae_restrict_of_forall_mem measurableSet_Ioo hp)
  rw [integral_const_mul, integral_add hiV hiL] at hbound
  change radL2Sq (radDk k R) ≤
    2 * k ^ 2 * (radVkSq k R + radL2Sq (deriv Z)) at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg k) (va_L_nonneg Z)))
    (by positivity))

private lemma va_sol_growth (F : ModalLinearFlow)
    {ν k T : ℝ} {R₀ : ℝ → ℂ} (hν : 0 < ν) (hk : k ≠ 0)
    (hT : 0 ≤ T) (hR₀ : IsRadialCore R₀) :
    modalHkSq (F.solR ν k R₀ T) (F.solZ ν k R₀ T) +
      2 * ν * (∫ t in (0 : ℝ)..T,
        va_diss k (F.solR ν k R₀ t) (F.solZ ν k R₀ t)) ≤
      Real.exp (2 * T) * modalHkSq R₀ (modalZ k R₀) := by
  let R := F.solR ν k R₀
  let Z := F.solZ ν k R₀
  let E := fun t => modalHkSq (R t) (Z t)
  let D := fun t => va_diss k (R t) (Z t)
  have hiD : IntervalIntegrable D volume 0 T :=
    (F.sol_time_integrable hν hk hT hR₀).1
  have hc : ContinuousOn E (Set.Icc (0 : ℝ) T) :=
    (F.sol_energy_cont hν hk hR₀).mono (fun _ hx => hx.1)
  have h0 : E 0 = modalHkSq R₀ (modalZ k R₀) := by
    unfold E modalHkSq
    rw [va_L_congr (F.solR_zero_time hν hk hR₀),
      va_L_congr (F.solZ_zero_time hν hk hR₀)]
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ v : ℝ,
      HasDerivAt E v t ∧ |v + 2 * ν * D t| ≤ 2 * E t := by
    intro t ht
    obtain ⟨hiR, hiZ, _⟩ := F.sol_slice_integrable hν hk hR₀ t ht.1.le
    have hcross := va_cross_estimate hiR hiZ
    refine ⟨_, F.sol_energy_hasDerivAt hν hk hR₀ t ht.1, ?_⟩
    change |2 * (∫ r in Set.Ioo (0 : ℝ) 1,
      (2 * r * (R t r * starRingEnd ℂ (Z t r)).re) * r) -
        2 * ν * D t + 2 * ν * D t| ≤ 2 * E t
    rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hcross (by norm_num)
  have h := va_growth (E := E) (D := fun t => 2 * ν * D t)
    (b := 2) (by norm_num) hT hc (fun _ _ => va_H_nonneg _ _)
    (hiD.const_mul _) (fun t _ =>
      mul_nonneg (by positivity) (va_diss_nonneg k (R t) (Z t))) hd
  rw [h0, intervalIntegral.integral_const_mul] at h
  exact h

private lemma va_sqrt_bound {x E C T : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (h : x ≤ C ^ 2 * Real.exp (2 * T) * E) :
    Real.sqrt x ≤ C * Real.exp T * Real.sqrt E := by
  have he : Real.exp (2 * T) = Real.exp T ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hh : x ≤ (C * Real.exp T * Real.sqrt E) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hE, ← he]
    exact h
  exact (Real.sqrt_le_sqrt hh).trans_eq
    (Real.sqrt_sq (by positivity))

/-- Linear energy inequality `(2.2)`:
`sup_{0 ≤ t ≤ T} ‖u(t)‖_{H_k} + √ν ‖q‖_{L²(0,T; L²_r)} ≤ C_K e^T ‖u(0)‖_{H_k}`. -/
theorem sol_energy_inequality (F : ModalLinearFlow)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0 : ℝ) ∉ K) :
    ∃ C > 0, ∀ {ν k T : ℝ} {R₀ : ℝ → ℂ},
      0 < ν → k ∈ K → 0 ≤ T → IsRadialCore R₀ →
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        modalHk (F.solR ν k R₀ t) (F.solZ ν k R₀ t) ≤
          C * Real.exp T * modalHk R₀ (modalZ k R₀)) ∧
      Real.sqrt ν * Real.sqrt (∫ t in (0 : ℝ)..T, radL2Sq (radDk k (F.solR ν k R₀ t))) ≤
        C * Real.exp T * modalHk R₀ (modalZ k R₀) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) K)
  let C := max 1 M
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C, hC0, ?_⟩
  intro ν k T R₀ hν hkK hT hR₀
  have hk : k ≠ 0 := by
    intro he
    exact hK0 (he ▸ hkK)
  have hkC : |k| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (hM k hkK).trans (le_max_right _ _)
  have hkC2 : k ^ 2 ≤ C ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg k) hkC 2
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  let R := F.solR ν k R₀
  let Z := F.solZ ν k R₀
  let E₀ := modalHkSq R₀ (modalZ k R₀)
  let D := fun t => va_diss k (R t) (Z t)
  let Q := fun t => radL2Sq (radDk k (R t))
  have hE₀ : 0 ≤ E₀ := va_H_nonneg _ _
  have hDn : ∀ s ≥ 0, 0 ≤ ∫ t in (0 : ℝ)..s, D t := by
    intro s hs
    exact intervalIntegral.integral_nonneg hs
      (fun t _ => va_diss_nonneg k (R t) (Z t))
  constructor
  · intro t ht
    have h := va_sol_growth F hν hk ht.1 hR₀
    have hb : modalHkSq (R t) (Z t) ≤ Real.exp (2 * t) * E₀ :=
      (le_add_of_nonneg_right
        (mul_nonneg (by positivity : 0 ≤ 2 * ν) (hDn t ht.1))).trans h
    apply va_sqrt_bound hC0.le hE₀
    calc
      _ ≤ Real.exp (2 * t) * E₀ := hb
      _ ≤ Real.exp (2 * T) * E₀ :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [ht.2])) hE₀
      _ ≤ C ^ 2 * Real.exp (2 * T) * E₀ :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (Real.exp_pos _).le hC2) hE₀
  · have hiD : IntervalIntegrable D volume 0 T :=
      (F.sol_time_integrable hν hk hT hR₀).1
    have hiQ : IntervalIntegrable Q volume 0 T :=
      (F.sol_time_integrable hν hk hT hR₀).2
    have hq := va_time_mono hT hiQ (hiD.const_mul (2 * k ^ 2))
      (fun t ht => (va_q_slice F hν hk hR₀ ht.1).2)
    rw [intervalIntegral.integral_const_mul] at hq
    have hd : 2 * ν * (∫ t in (0 : ℝ)..T, D t) ≤
        Real.exp (2 * T) * E₀ :=
      (le_add_of_nonneg_left (va_H_nonneg (R T) (Z T))).trans
        (va_sol_growth F hν hk hT hR₀)
    rw [← Real.sqrt_mul hν.le]
    apply va_sqrt_bound hC0.le hE₀
    calc
      ν * (∫ t in (0 : ℝ)..T, Q t) ≤
          ν * (2 * k ^ 2 * (∫ t in (0 : ℝ)..T, D t)) :=
        mul_le_mul_of_nonneg_left hq hν.le
      _ = k ^ 2 * (2 * ν * (∫ t in (0 : ℝ)..T, D t)) := by ring
      _ ≤ k ^ 2 * (Real.exp (2 * T) * E₀) :=
        mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      _ ≤ C ^ 2 * (Real.exp (2 * T) * E₀) :=
        mul_le_mul_of_nonneg_right hkC2 (by positivity)
      _ = _ := by ring

private def va_weight (α : ℝ) (d : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (α * d r)

private def va_weighted (α : ℝ) (d : ℝ → ℝ) (P : ℝ → ℂ) (r : ℝ) : ℂ :=
  (va_weight α d r : ℂ) * P r

private def va_W (k α : ℝ) (Y : ℝ → ℂ) : ℝ :=
  radVkSq k Y + α ^ 2 * radL2Sq Y

private def va_comm (ζ : ℝ → ℝ) (P : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((2 * deriv ζ r : ℝ) : ℂ) * deriv P r +
    ((deriv (deriv ζ) r + deriv ζ r / r : ℝ) : ℂ) * P r

private lemma va_weight_deriv {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d)
    (α r : ℝ) :
    HasDerivAt (va_weight α d)
      (va_weight α d r * (α * deriv d r)) r := by
  exact (((hd.differentiable (by simp) r).hasDerivAt.const_mul α).exp)

private lemma va_weight_bounds {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d)
    (hd' : ∀ r, |deriv d r| ≤ 1)
    (hM : ∃ M, ∀ r ∈ Set.Ioo (0 : ℝ) 1, d r ≤ M)
    {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ∞ (va_weight α d) ∧
    (∀ r, 0 < va_weight α d r) ∧
    (∃ M, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      va_weight α d r ≤ M ∧ |deriv (va_weight α d) r| ≤ M) := by
  obtain ⟨M, hM⟩ := hM
  have hc : ContDiff ℝ ∞ (va_weight α d) := by
    unfold va_weight
    fun_prop
  refine ⟨hc, fun _ => Real.exp_pos _, Real.exp (α * M) * (1 + α), ?_⟩
  intro r hr
  have hw : va_weight α d r ≤ Real.exp (α * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM r hr) hα.le)
  have hw0 : 0 < va_weight α d r := Real.exp_pos _
  constructor
  · exact hw.trans (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith))
  · rw [(va_weight_deriv hd α r).deriv, abs_mul, abs_mul,
      abs_of_pos hw0, abs_of_pos hα]
    have h : α * |deriv d r| ≤ 1 + α := by
      nlinarith [hd' r]
    exact mul_le_mul hw h (by positivity) (Real.exp_pos _).le

private lemma va_weighted_deriv {d : ℝ → ℝ} {P : ℝ → ℂ}
    (hd : ContDiff ℝ ∞ d) {r : ℝ} (hP : ContDiffAt ℝ ∞ P r) (α : ℝ) :
    HasDerivAt (va_weighted α d P)
      (((va_weight α d r * (α * deriv d r) : ℝ) : ℂ) * P r +
        (va_weight α d r : ℂ) * deriv P r) r :=
  (va_cast_deriv (va_weight_deriv hd α r)).mul (va_has_deriv hP)

private lemma va_weight_form_point {d : ℝ → ℝ} {P : ℝ → ℂ}
    (hd : ContDiff ℝ ∞ d) {r : ℝ} (hP : ContDiffAt ℝ ∞ P r)
    (ν k α : ℝ) :
    let w := va_weight α d
    let Y := va_weighted α d P
    (-(ν : ℂ) * (deriv P r *
        deriv (fun y => ((w y ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (P y)) r +
        (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * ((w r ^ 2 : ℝ) : ℂ) *
          ((‖P r‖ ^ 2 : ℝ) : ℂ)) -
      Complex.I * (radBaseB k r : ℂ) * ((w r ^ 2 : ℝ) : ℂ) *
        ((‖P r‖ ^ 2 : ℝ) : ℂ)).re * r =
      -ν * ((‖deriv Y r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖Y r‖ ^ 2) * r) +
        ν * ((deriv d r) ^ 2 * (α ^ 2 * (‖Y r‖ ^ 2 * r))) := by
  have hc : HasDerivAt (fun y => starRingEnd ℂ (P y))
      (starRingEnd ℂ (deriv P r)) r :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
      (va_has_deriv hP)
  have htest := (va_cast_deriv ((va_weight_deriv hd α r).pow 2)).mul hc
  change HasDerivAt
    (fun y => ((va_weight α d y ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (P y))
    _ r at htest
  dsimp only
  rw [htest.deriv, (va_weighted_deriv hd hP α).deriv]
  unfold va_weighted
  simp only [Pi.pow_apply, Complex.sq_norm, Complex.normSq_apply]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.conj_re,
    Complex.conj_im, pow_two]; ring

private lemma va_weighted_growth (F : ModalLinearFlow)
    {ν k T α : ℝ} {ψ : ℝ → ℂ} {d : ℝ → ℝ}
    (hν : 0 < ν) (hk : k ≠ 0) (hT : 0 ≤ T) (hψ : IsRadialCore ψ)
    (hα : 0 < α) (hd : ContDiff ℝ ∞ d)
    (hd0 : ∀ r ∈ tsupport ψ, d r = 0)
    (hd' : ∀ r, |deriv d r| ≤ 1)
    (hM : ∃ M, ∀ r ∈ Set.Ioo (0 : ℝ) 1, d r ≤ M) :
    let Y := fun t => va_weighted α d (F.adjP ν k ψ t)
    IntervalIntegrable (fun t => va_W k α (Y t)) volume 0 T ∧
    2 * ν * (∫ t in (0 : ℝ)..T, va_W k α (Y t)) ≤
      Real.exp (4 * ν * α ^ 2 * T) * radL2Sq ψ := by
  let P := F.adjP ν k ψ
  let w := va_weight α d
  let φ := fun r => w r ^ 2
  let Y := fun t => va_weighted α d (P t)
  let E := fun t => radL2Sq (Y t)
  let V := fun t => radVkSq k (Y t)
  let W := fun t => va_W k α (Y t)
  obtain ⟨hw, hwpos, hwb⟩ := va_weight_bounds hd hd' hM hα
  have hφ : ContDiff ℝ ∞ φ := hw.pow 2
  have hφ0 : ∀ r, 0 ≤ φ r := fun r => sq_nonneg _
  have hφb : ∃ M, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      φ r ≤ M ∧ |deriv φ r| ≤ M := by
    obtain ⟨B, hB⟩ := hwb
    refine ⟨2 * B ^ 2, ?_⟩
    intro r hr
    obtain ⟨h₁, h₂⟩ := hB r hr
    have hw₀ : 0 < w r := hwpos r
    have hB₀ : 0 < B := hw₀.trans_le h₁
    have hpow := pow_le_pow_left₀ hw₀.le h₁ 2
    constructor
    · change w r ^ 2 ≤ _
      nlinarith
    · have hder : HasDerivAt φ (2 * w r * deriv w r) r := by
        convert ((hw.differentiable (by simp) r).hasDerivAt.pow 2) using 1
        norm_num [w, φ]
      rw [hder.deriv, abs_mul, abs_of_pos (by positivity : 0 < 2 * w r)]
      change |deriv w r| ≤ B at h₂
      calc
        _ ≤ 2 * B * B :=
          mul_le_mul (by linarith) h₂ (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have hweight := F.adjP_weighted_integrable hν hk hT hψ hw hwpos hwb
  have hEeq : (fun s => ∫ r in Set.Ioo (0 : ℝ) 1,
      φ r * ‖P s r‖ ^ 2 * r) = E := by
    funext s
    unfold E radL2Sq
    apply integral_congr_ae
    filter_upwards with r
    simp only [Y, va_weighted, φ, w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hc : ContinuousOn E (Set.Icc (0 : ℝ) T) := by
    rw [← hEeq]
    exact (F.adjP_weighted_cont hν hk hψ hφ hφ0 hφb).mono (fun _ hx => hx.1)
  have hiV : IntervalIntegrable V volume 0 T := hweight.2
  have hiE : IntervalIntegrable E volume 0 T := hc.intervalIntegrable_of_Icc hT
  have hiW : IntervalIntegrable W volume 0 T := hiV.add (hiE.const_mul (α ^ 2))
  have hE₀ : E 0 = radL2Sq ψ := by
    apply va_L_congr
    intro r hr
    change (va_weight α d r : ℂ) * F.adjP ν k ψ 0 r = ψ r
    rw [F.adjP_zero_time hν hk hψ r hr]
    by_cases h : ψ r = 0
    · simp [h]
    · have hs : r ∈ tsupport ψ := subset_tsupport ψ h
      simp [va_weight, hd0 r hs]
  have hsm : ContDiffOn ℝ ∞ (Function.uncurry P)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
    apply (F.adjP_smooth hν hk hψ).mono
    intro x hx
    exact ⟨le_of_lt hx.1, hx.2⟩
  have hdE : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ v : ℝ,
      HasDerivAt E v t ∧ |v + 2 * ν * W t| ≤ 4 * ν * α ^ 2 * E t := by
    intro t ht
    let L := fun r : ℝ => ‖Y t r‖ ^ 2 * r
    let J := fun r : ℝ =>
      (‖deriv (Y t) r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖Y t r‖ ^ 2) * r
    let U := fun r : ℝ => (deriv d r) ^ 2 * (α ^ 2 * L r)
    have hiL : IntegrableOn L (Set.Ioo (0 : ℝ) 1) :=
      (hweight.1 t ⟨ht.1.le, ht.2.le⟩).1
    have hiJ : IntegrableOn J (Set.Ioo (0 : ℝ) 1) :=
      (hweight.1 t ⟨ht.1.le, ht.2.le⟩).2
    have hLp : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ L r :=
      fun _ hr => mul_nonneg (sq_nonneg _) hr.1.le
    have hUp : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ U r :=
      fun r hr => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hLp r hr))
    have hUb : ∀ r ∈ Set.Ioo (0 : ℝ) 1, U r ≤ α ^ 2 * L r := by
      intro r hr
      have hds : (deriv d r) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hd' r) 2
      exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (hLp r hr)) hds
    have hdcont : Continuous (deriv d) := (va_smooth_deriv_global hd).continuous
    have hiU : IntegrableOn U (Set.Ioo (0 : ℝ) 1) := by
      apply Integrable.mono' (hiL.const_mul (α ^ 2))
      · exact (hdcont.pow 2).aestronglyMeasurable.mul
          (hiL.const_mul (α ^ 2)).aestronglyMeasurable
      · apply ae_restrict_of_forall_mem measurableSet_Ioo
        intro r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (hUp r hr)]
        exact hUb r hr
    let u := ∫ r in Set.Ioo (0 : ℝ) 1, U r
    have hu0 : 0 ≤ u :=
      integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo hUp)
    have hu : u ≤ α ^ 2 * E t := by
      have hu' := integral_mono_ae hiU (hiL.const_mul (α ^ 2))
        (ae_restrict_of_forall_mem measurableSet_Ioo hUb)
      rw [integral_const_mul] at hu'
      exact hu'
    have hform := F.adjP_weighted_form hν hk hψ hφ hφ0 hφb t ht.1
    change HasDerivAt (fun s => ∫ r in Set.Ioo (0 : ℝ) 1,
      φ r * ‖P s r‖ ^ 2 * r) _ t at hform
    rw [hEeq] at hform
    have hval :
        (∫ r in Set.Ioo (0 : ℝ) 1,
          (-(ν : ℂ) * (deriv (P t) r *
              deriv (fun y => (φ y : ℂ) * starRingEnd ℂ (P t y)) r +
              (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * (φ r : ℂ) *
                ((‖P t r‖ ^ 2 : ℝ) : ℂ)) -
            Complex.I * (radBaseB k r : ℂ) * (φ r : ℂ) *
              ((‖P t r‖ ^ 2 : ℝ) : ℂ)).re * r) =
          -ν * V t + ν * u := by
      calc
        _ = ∫ r in Set.Ioo (0 : ℝ) 1, -ν * J r + ν * U r := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact va_weight_form_point hd (va_radial_smooth hsm ht.1 hr) ν k α
        _ = _ := by
          rw [integral_add (hiJ.const_mul (-ν)) (hiU.const_mul ν),
            integral_const_mul, integral_const_mul]
          rfl
    refine ⟨2 * (-ν * V t + ν * u), ?_, ?_⟩
    · rw [← hval]
      exact hform
    · change |2 * (-ν * V t + ν * u) + 2 * ν * (V t + α ^ 2 * E t)| ≤ _
      have hEp : 0 ≤ E t := va_L_nonneg _
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg hν.le hu0,
          mul_nonneg (mul_nonneg hν.le (sq_nonneg α)) hEp]
      · nlinarith [mul_le_mul_of_nonneg_left hu hν.le]
  have hgrow := va_growth (E := E) (D := fun t => 2 * ν * W t)
    (b := 4 * ν * α ^ 2) (by positivity) hT hc
    (fun _ _ => va_L_nonneg _) (hiW.const_mul _)
    (fun t _ => mul_nonneg (by positivity)
      (add_nonneg (va_V_nonneg k (Y t))
        (mul_nonneg (sq_nonneg α) (va_L_nonneg (Y t))))) hdE
  rw [intervalIntegral.integral_const_mul, hE₀] at hgrow
  exact ⟨hiW, (le_add_of_nonneg_left (va_L_nonneg (Y T))).trans hgrow⟩

private lemma va_cutoff_bounds {ζ : ℝ → ℝ} (hζ : IsRealRadialCore ζ) :
    ∃ L > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      |deriv ζ r| ≤ L ∧ |deriv (deriv ζ) r| ≤ L := by
  have h₁ : ContDiff ℝ ∞ (deriv ζ) := va_smooth_deriv_global hζ.1
  have h₂ : ContDiff ℝ ∞ (deriv (deriv ζ)) := va_smooth_deriv_global h₁
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h₁.continuous.abs.add h₂.continuous.abs).continuousOn
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro r hr
  have h := hB r ⟨hr.1.le, hr.2.le⟩
  rw [Real.norm_eq_abs, abs_of_nonneg
    (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h
  change |deriv ζ r| + |deriv (deriv ζ) r| ≤ B at h
  constructor <;> linarith [le_abs_self B, abs_nonneg (deriv ζ r),
    abs_nonneg (deriv (deriv ζ) r)]

private lemma va_weighted_spatial {d : ℝ → ℝ} {P : ℝ → ℂ} {α r : ℝ}
    (hd : ContDiff ℝ ∞ d) (hd' : ∀ x, |deriv d x| ≤ 1)
    (hα : 0 < α) (hP : ContDiffAt ℝ ∞ P r) :
    let Y := va_weighted α d P
    va_weight α d r * ‖P r‖ = ‖Y r‖ ∧
    va_weight α d r * ‖deriv P r‖ ≤ ‖deriv Y r‖ + α * ‖Y r‖ := by
  let w := va_weight α d r
  let Y := va_weighted α d P
  have hw : 0 < w := Real.exp_pos _
  have hy : w * ‖P r‖ = ‖Y r‖ := by
    simp [Y, va_weighted, Complex.norm_real, Real.norm_eq_abs,
      w, abs_of_pos (show 0 < va_weight α d r from hw)]
  refine ⟨hy, ?_⟩
  have hder : (w : ℂ) * deriv P r =
      deriv Y r - ((w * (α * deriv d r) : ℝ) : ℂ) * P r := by
    rw [(va_weighted_deriv hd hP α).deriv]
    dsimp [w]
    ring
  have hn := norm_sub_le (deriv Y r) (((w * (α * deriv d r) : ℝ) : ℂ) * P r)
  rw [← hder] at hn
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hw, abs_of_pos hα] at hn
  have hb : w * (α * |deriv d r|) * ‖P r‖ ≤ α * ‖Y r‖ := by
    rw [← hy]
    calc
      _ ≤ w * (α * 1) * ‖P r‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hd' r) hα.le) hw.le) (norm_nonneg _)
      _ = _ := by ring
  exact hn.trans (add_le_add le_rfl hb)

private lemma va_comm_point {d ζ : ℝ → ℝ} {P : ℝ → ℂ} {α d₀ L r : ℝ}
    (hd : ContDiff ℝ ∞ d) (hd' : ∀ x, |deriv d x| ≤ 1)
    (hsep : ∀ x ∈ tsupport (deriv ζ), d₀ ≤ d x)
    (hα : 0 < α) (hL : 0 < L)
    (hζ : |deriv ζ r| ≤ L ∧ |deriv (deriv ζ) r| ≤ L)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hP : ContDiffAt ℝ ∞ P r) :
    let Y := va_weighted α d P
    ‖va_comm ζ P r‖ ≤
      2 * L * Real.exp (-(α * d₀)) *
        (‖deriv Y r‖ + α * ‖Y r‖ + r⁻¹ * ‖Y r‖) := by
  let Y := va_weighted α d P
  let w := va_weight α d r
  have hw : 0 < w := Real.exp_pos _
  have hr0 := hr.1
  have hri : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr.2.le
  by_cases hs : r ∈ tsupport (deriv ζ)
  · have hw₀ : Real.exp (α * d₀) ≤ w :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsep r hs) hα.le)
    obtain ⟨hy, hdy⟩ := va_weighted_spatial hd hd' hα hP
    have hcoeff : |deriv (deriv ζ) r + deriv ζ r / r| ≤ 2 * L * r⁻¹ := by
      calc
        _ ≤ |deriv (deriv ζ) r| + |deriv ζ r / r| := abs_add_le _ _
        _ = |deriv (deriv ζ) r| + |deriv ζ r| * r⁻¹ := by
          rw [abs_div, abs_of_pos hr0, div_eq_mul_inv]
        _ ≤ L + L * r⁻¹ :=
          add_le_add hζ.2 (mul_le_mul_of_nonneg_right hζ.1 (by positivity))
        _ ≤ _ := by nlinarith
    have hcomm : ‖va_comm ζ P r‖ ≤
        2 * L * ‖deriv P r‖ + 2 * L * r⁻¹ * ‖P r‖ := by
      unfold va_comm
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hζ.1 (by norm_num)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
    have hmain : Real.exp (α * d₀) * ‖va_comm ζ P r‖ ≤
        2 * L * (‖deriv Y r‖ + α * ‖Y r‖ + r⁻¹ * ‖Y r‖) := by
      calc
        _ ≤ w * ‖va_comm ζ P r‖ :=
          mul_le_mul_of_nonneg_right hw₀ (norm_nonneg _)
        _ ≤ w * (2 * L * ‖deriv P r‖ + 2 * L * r⁻¹ * ‖P r‖) :=
          mul_le_mul_of_nonneg_left hcomm hw.le
        _ = 2 * L * (w * ‖deriv P r‖ + r⁻¹ * (w * ‖P r‖)) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add hdy (le_of_eq (congrArg (fun x => r⁻¹ * x) hy))
    rw [Real.exp_neg]
    calc
      _ ≤ (Real.exp (α * d₀))⁻¹ *
          (2 * L * (‖deriv Y r‖ + α * ‖Y r‖ + r⁻¹ * ‖Y r‖)) :=
        (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hmain
      _ = _ := by ring
  · have h₁ : deriv ζ r = 0 := image_eq_zero_of_notMem_tsupport hs
    have h₂ : deriv (deriv ζ) r = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hs (tsupport_deriv_subset h)
    simp only [va_comm, h₁, h₂, mul_zero, zero_div, add_zero, Complex.ofReal_zero,
      zero_mul, norm_zero]
    positivity

private lemma va_young (m q a b c e : ℝ) :
    m * q * (a + b + c) ≤ 2 * (q ^ 2 + m ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2)) := by
  nlinarith [sq_nonneg (q - m * a), sq_nonneg (q - m * b),
    sq_nonneg (q - m * c), sq_nonneg q, sq_nonneg (m * a),
    sq_nonneg (m * b), sq_nonneg (m * c), sq_nonneg (m * e)]

private lemma va_comm_pair {d ζ : ℝ → ℝ} {P q : ℝ → ℂ} {α d₀ L k m : ℝ}
    (hd : ContDiff ℝ ∞ d) (hd' : ∀ x, |deriv d x| ≤ 1)
    (hsep : ∀ x ∈ tsupport (deriv ζ), d₀ ≤ d x)
    (hα : 0 < α) (hL : 0 < L) (hm : 0 < m)
    (hζ : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      |deriv ζ r| ≤ L ∧ |deriv (deriv ζ) r| ≤ L)
    (hP : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ P r)
    (hiq : IntegrableOn (fun r => ‖q r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1))
    (hiY : IntegrableOn (fun r => ‖va_weighted α d P r‖ ^ 2 * r)
      (Set.Ioo (0 : ℝ) 1))
    (hiV : IntegrableOn (fun r => (‖deriv (va_weighted α d P) r‖ ^ 2 +
      (r⁻¹ ^ 2 + k ^ 2) * ‖va_weighted α d P r‖ ^ 2) * r)
      (Set.Ioo (0 : ℝ) 1)) :
    m * ‖radPair q (va_comm ζ P)‖ ≤
      4 * L * Real.exp (-(α * d₀)) *
        (radL2Sq q + m ^ 2 * va_W k α (va_weighted α d P)) := by
  let Y := va_weighted α d P
  let A := 4 * L * Real.exp (-(α * d₀))
  let Q := fun r : ℝ => ‖q r‖ ^ 2 * r
  let V := fun r : ℝ =>
    (‖deriv Y r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖Y r‖ ^ 2) * r
  let E := fun r : ℝ => ‖Y r‖ ^ 2 * r
  let f := fun r : ℝ => q r * va_comm ζ P r * (r : ℂ)
  let g := fun r => A * (Q r + m ^ 2 * (V r + α ^ 2 * E r))
  have hi : IntegrableOn g (Set.Ioo (0 : ℝ) 1) :=
    (hiq.add ((hiV.add (hiY.const_mul (α ^ 2))).const_mul (m ^ 2))).const_mul A
  have hp : ∀ r ∈ Set.Ioo (0 : ℝ) 1, m * ‖f r‖ ≤ g r := by
    intro r hr
    have hr0 := hr.1
    have hcomm := va_comm_point hd hd' hsep hα hL (hζ r hr) hr (hP r hr)
    have hy := va_young m ‖q r‖ ‖deriv Y r‖ (α * ‖Y r‖)
      (r⁻¹ * ‖Y r‖) (k * ‖Y r‖)
    unfold f
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    calc
      _ ≤ m * (‖q r‖ * (2 * L * Real.exp (-(α * d₀)) *
          (‖deriv Y r‖ + α * ‖Y r‖ + r⁻¹ * ‖Y r‖)) * r) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcomm (norm_nonneg _)) hr0.le) hm.le
      _ = (2 * L * Real.exp (-(α * d₀)) * r) *
          (m * ‖q r‖ * (‖deriv Y r‖ + α * ‖Y r‖ + r⁻¹ * ‖Y r‖)) := by ring
      _ ≤ (2 * L * Real.exp (-(α * d₀)) * r) *
          (2 * (‖q r‖ ^ 2 + m ^ 2 *
            (‖deriv Y r‖ ^ 2 + (α * ‖Y r‖) ^ 2 +
             (r⁻¹ * ‖Y r‖) ^ 2 + (k * ‖Y r‖) ^ 2))) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = g r := by
        unfold g A Q V E
        ring
  have hbound := va_integral_upper (f := fun r => m * ‖f r‖) hi
    (fun _ _ => by positivity) hp
  have hiVE : IntegrableOn (fun r => V r + α ^ 2 * E r)
      (Set.Ioo (0 : ℝ) 1) := hiV.add (hiY.const_mul (α ^ 2))
  have hiVE' : IntegrableOn (fun r => m ^ 2 * (V r + α ^ 2 * E r))
      (Set.Ioo (0 : ℝ) 1) := hiVE.const_mul _
  change IntegrableOn Q (Set.Ioo (0 : ℝ) 1) at hiq
  change IntegrableOn V (Set.Ioo (0 : ℝ) 1) at hiV
  change IntegrableOn E (Set.Ioo (0 : ℝ) 1) at hiY
  unfold g at hbound
  rw [integral_const_mul, integral_const_mul,
    integral_add hiq hiVE', integral_const_mul,
    integral_add hiV (hiY.const_mul (α ^ 2)), integral_const_mul] at hbound
  exact (mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm f) hm.le).trans hbound

private def va_pairing (F : ModalLinearFlow) (ν k T : ℝ)
    (R₀ ψ : ℝ → ℂ) (ζ : ℝ → ℝ) (t : ℝ) : ℂ :=
  radPair (F.solR ν k R₀ t)
    (radDk k (fun r => (ζ r : ℂ) * F.adjP ν k ψ (T - t) r))

private lemma va_joint_deriv {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => deriv (f t)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let g := Function.uncurry f
  let e : ℝ × ℝ := (0, 1)
  intro p hp
  have hU := (isOpen_Ioi.prod isOpen_Ioo).mem_nhds hp
  have hg : ContDiffAt ℝ ∞ g p := hf.contDiffAt hU
  have hg' : ContDiffAt ℝ ∞ (fderiv ℝ g) p :=
    hg.fderiv_right (by simp)
  have hc : ContDiffAt ℝ ∞ (fun x => fderiv ℝ g x e) p :=
    (ContinuousLinearMap.apply ℝ ℂ e).contDiff.contDiffAt.comp p hg'
  have he : Function.uncurry (fun t => deriv (f t)) =ᶠ[𝓝 p]
      (fun x => fderiv ℝ g x e) := by
    filter_upwards [hU] with x hx
    have hs : ContDiffAt ℝ ∞ g x :=
      hf.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds hx)
    have hpath : HasDerivAt (fun r : ℝ => (x.1, r)) e x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      x.2 hpath).deriv
  exact (hc.congr_of_eventuallyEq he).contDiffWithinAt

private lemma va_joint_D {f : ℝ → ℝ → ℂ} (k : ℝ)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => radDk k (f t)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hf' := va_joint_deriv hf
  have hf'' := va_joint_deriv hf'
  intro p hp
  have hU := (isOpen_Ioi.prod isOpen_Ioo).mem_nhds hp
  have h₀ := hf.contDiffAt hU
  have h₁ := hf'.contDiffAt hU
  have h₂ := hf''.contDiffAt hU
  have hr : p.2 ≠ 0 := hp.2.1.ne'
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
    Function.uncurry (fun t => deriv (deriv (f t))) x +
    ((x.2⁻¹ : ℝ) : ℂ) * Function.uncurry (fun t => deriv (f t)) x -
    ((x.2⁻¹ ^ 2 + k ^ 2 : ℝ) : ℂ) * Function.uncurry f x) p
  have hi : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => x.2⁻¹) p := by
    fun_prop (disch := assumption)
  have hj : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => x.2⁻¹ ^ 2 + k ^ 2) p := by
    exact (hi.pow 2).add contDiffAt_const
  have hiC : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => ((x.2⁻¹ : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hi
  have hjC : ContDiffAt ℝ ∞
      (fun x : ℝ × ℝ => ((x.2⁻¹ ^ 2 + k ^ 2 : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hj
  exact (h₂.add (hiC.mul h₁)).sub (hjC.mul h₀)

private lemma va_joint_cut {f : ℝ → ℝ → ℂ} {ζ : ℝ → ℝ}
    (hζ : IsRealRadialCore ζ)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (Function.uncurry
      (fun t r => (ζ r : ℂ) * f t r))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hz : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (ζ x.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hζ.1.comp contDiff_snd)
  exact hz.contDiffOn.mul hf

private lemma va_cut_support (ζ : ℝ → ℝ) (f : ℝ → ℂ) :
    tsupport (fun r => (ζ r : ℂ) * f r) ⊆ tsupport ζ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro r hr
  by_contra hn
  have hz := image_eq_zero_of_notMem_tsupport hn
  exact hr (by simp [hz])

private lemma va_cut_core {ζ : ℝ → ℝ} {f : ℝ → ℂ}
    (hζ : IsRealRadialCore ζ)
    (hf : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ f r) :
    IsRadialCore (fun r => (ζ r : ℂ) * f r) := by
  have hs := va_cut_support ζ f
  refine ⟨?_, ?_, hs.trans hζ.2.2⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro r
    by_cases hr : r ∈ tsupport ζ
    · have hz : ContDiff ℝ ∞ (fun x => (ζ x : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hζ.1
      exact hz.contDiffAt.mul (hf r (hζ.2.2 hr))
    · have he : (fun x => (ζ x : ℂ) * f x) =ᶠ[𝓝 r]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hr] with x hx
        have hx' : x ∉ tsupport ζ := hx
        simp [image_eq_zero_of_notMem_tsupport hx']
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq he
  · exact IsCompact.of_isClosed_subset hζ.2.1 (isClosed_tsupport _) hs

private lemma va_D_zero {f : ℝ → ℂ} {r : ℝ} (k : ℝ)
    (hr : r ∉ tsupport f) : radDk k f r = 0 := by
  have h₀ := image_eq_zero_of_notMem_tsupport hr
  have h₁ := deriv_of_notMem_tsupport hr
  have hr' : r ∉ tsupport (deriv f) :=
    fun h => hr (tsupport_deriv_subset h)
  have h₂ := deriv_of_notMem_tsupport hr'
  simp [radDk, h₀, h₁, h₂]

private lemma va_symm {f g : ℝ → ℂ} {k : ℝ}
    (hf : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ f r)
    (hg : IsRadialCore g) :
    radPair f (radDk k g) = radPair (radDk k f) g := by
  obtain ⟨χ, hχ, U, hU, hsub, hone⟩ := exists_cutoff hg
  let f₁ := fun r => (χ r : ℂ) * f r
  have hf₁ : IsRadialCore f₁ := va_cut_core hχ hf
  have he : ∀ r ∈ tsupport g, f₁ =ᶠ[𝓝 r] f := by
    intro r hr
    filter_upwards [hU.mem_nhds (hsub hr)] with x hx
    simp [f₁, hone x hx]
  calc
    _ = radPair f₁ (radDk k g) := by
      unfold radPair
      apply integral_congr_ae
      filter_upwards with r
      by_cases hr : r ∈ tsupport g
      · rw [(he r hr).eq_of_nhds]
      · simp [va_D_zero k hr]
    _ = radPair (radDk k f₁) g := radPair_radDk_symm hf₁ hg
    _ = _ := by
      unfold radPair
      apply integral_congr_ae
      filter_upwards with r
      by_cases hr : r ∈ tsupport g
      · rw [va_Dk_congr (k := k) (he r hr)]
      · simp [image_eq_zero_of_notMem_tsupport hr]

private lemma va_restrict {K : Set ℝ} (hK : IsCompact K)
    (hsub : K ⊆ Set.Ioo (0 : ℝ) 1)
    {f : ℝ → ℂ} (hz : ∀ r ∉ K, f r = 0) :
    (∫ r in Set.Ioo (0 : ℝ) 1, f r) = ∫ r in K, f r := by
  have he : (Set.Ioo (0 : ℝ) 1).indicator f = K.indicator f := by
    funext r
    by_cases hr : r ∈ K
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hsub hr)]
    · rw [Set.indicator_of_notMem hr]
      by_cases hr' : r ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hr', hz r hr]
      · rw [Set.indicator_of_notMem hr']
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator hK.measurableSet, he]

private lemma va_pair_cut_D {ζ : ℝ → ℝ} (hζ : IsRealRadialCore ζ)
    (f g : ℝ → ℂ) (k : ℝ) :
    radPair f (radDk k (fun r => (ζ r : ℂ) * g r)) =
      ∫ r in tsupport ζ, f r * radDk k (fun x => (ζ x : ℂ) * g x) r * (r : ℂ) := by
  apply va_restrict hζ.2.1 hζ.2.2
  intro r hr
  have hn : r ∉ tsupport (fun x => (ζ x : ℂ) * g x) :=
    fun h => hr (va_cut_support ζ g h)
  simp [va_D_zero k hn]

private lemma va_pair_cut {ζ : ℝ → ℝ} (hζ : IsRealRadialCore ζ)
    (f g : ℝ → ℂ) :
    radPair f (fun r => (ζ r : ℂ) * g r) =
      ∫ r in tsupport ζ, f r * ((ζ r : ℂ) * g r) * (r : ℂ) := by
  apply va_restrict hζ.2.1 hζ.2.2
  intro r hr
  simp [image_eq_zero_of_notMem_tsupport hr]

private lemma va_D_product {ζ : ℝ → ℝ} {P : ℝ → ℂ} {r k : ℝ}
    (hζ : IsRealRadialCore ζ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hP : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ P x) :
    radDk k (fun x => (ζ x : ℂ) * P x) r =
      (ζ r : ℂ) * radDk k P r + va_comm ζ P r := by
  have hz : ∀ x, HasDerivAt (fun y => (ζ y : ℂ)) ((deriv ζ x : ℝ) : ℂ) x :=
    fun x => va_cast_deriv ((hζ.1.differentiable (by simp) x).hasDerivAt)
  have hz' : HasDerivAt (fun y => ((deriv ζ y : ℝ) : ℂ))
      ((deriv (deriv ζ) r : ℝ) : ℂ) r :=
    va_cast_deriv (((va_smooth_deriv_global hζ.1).differentiable
      (by simp) r).hasDerivAt)
  have he : deriv (fun x => (ζ x : ℂ) * P x) =ᶠ[𝓝 r]
      (fun x => ((deriv ζ x : ℝ) : ℂ) * P x + (ζ x : ℂ) * deriv P x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact ((hz x).mul (va_has_deriv (hP x hx))).deriv
  have h₂ : HasDerivAt
      (fun x => ((deriv ζ x : ℝ) : ℂ) * P x + (ζ x : ℂ) * deriv P x)
      ((((deriv (deriv ζ) r : ℝ) : ℂ) * P r + ((deriv ζ r : ℝ) : ℂ) * deriv P r) +
        (((deriv ζ r : ℝ) : ℂ) * deriv P r + (ζ r : ℂ) * deriv (deriv P) r)) r :=
    (hz'.mul (va_has_deriv (hP r hr))).add
      ((hz r).mul (va_has_deriv (va_smooth_deriv (hP r hr))))
  unfold radDk va_comm
  rw [he.deriv_eq, h₂.deriv, he.eq_of_nhds]
  push_cast
  simp only [div_eq_mul_inv]
  ring

private lemma va_forward {f : ℝ → ℝ → ℂ} {S K : Set ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1))
    (hS : ∀ t ∈ S, 0 < t) (hK : K ⊆ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun x : ℝ × ℝ => f x.1 x.2) (S ×ˢ K) :=
  hf.continuousOn.mono (fun x hx => ⟨hS x.1 hx.1, hK hx.2⟩)

private lemma va_backward {f : ℝ → ℝ → ℂ} {S K U : Set ℝ} {T : ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (U ×ˢ Set.Ioo (0 : ℝ) 1))
    (hS : ∀ t ∈ S, T - t ∈ U) (hK : K ⊆ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun x : ℝ × ℝ => f (T - x.1) x.2) (S ×ˢ K) := by
  have hc : Continuous (fun x : ℝ × ℝ => (T - x.1, x.2)) := by fun_prop
  exact hf.continuousOn.comp hc.continuousOn
    (fun x hx => ⟨hS x.1 hx.1, hK hx.2⟩)

private lemma va_slice_cont {S K : Set ℝ} {f : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ K))
    {t : ℝ} (ht : t ∈ S) : ContinuousOn (f t) K := by
  have hc : Continuous (fun r : ℝ => (t, r)) := by fun_prop
  exact hf.comp hc.continuousOn (fun r hr => ⟨ht, hr⟩)

private lemma va_compact_integral_cont {S K : Set ℝ} {f : ℝ → ℝ → ℂ}
    (hS : IsCompact S) (hK : IsCompact K)
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ K)) :
    ContinuousOn (fun t => ∫ r in K, f t r) S := by
  obtain ⟨M, hM⟩ := (hS.prod hK).exists_bound_of_continuousOn hf
  intro t ht
  have hi : IntegrableOn (fun _ : ℝ => M) K :=
    continuousOn_const.integrableOn_compact hK
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (va_slice_cont hf hs).aestronglyMeasurable hK.measurableSet
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_restrict_of_forall_mem hK.measurableSet
      (fun r hr => hM (s, r) ⟨hs, hr⟩)
  · exact hi
  · apply ae_restrict_of_forall_mem hK.measurableSet
    intro r hr
    have hc : Continuous (fun s : ℝ => (s, r)) := by fun_prop
    have hc' : ContinuousOn (fun s => f s r) S :=
      hf.comp hc.continuousOn (fun s hs => ⟨hs, hr⟩)
    exact hc' t ht

private lemma va_compact_integral_deriv {K : Set ℝ} {f g : ℝ → ℝ → ℂ}
    {t T : ℝ} (hK : IsCompact K) (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hf : ContinuousOn (Function.uncurry f) (Set.Ioo (0 : ℝ) T ×ˢ K))
    (hg : ContinuousOn (Function.uncurry g) (Set.Ioo (0 : ℝ) T ×ˢ K))
    (hd : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ r ∈ K,
      HasDerivAt (fun x => f x r) (g s r) s) :
    HasDerivAt (fun s => ∫ r in K, f s r) (∫ r in K, g t r) t := by
  let S := Set.Icc (t / 2) ((T + t) / 2)
  have hn : S ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hs : S ⊆ Set.Ioo (0 : ℝ) T := by
    intro s h
    exact ⟨by linarith [ht.1, h.1], by linarith [ht.2, h.2]⟩
  have hgc : ContinuousOn (Function.uncurry g) (S ×ˢ K) :=
    hg.mono (fun _ h => ⟨hs h.1, h.2⟩)
  have hSc : IsCompact S := isCompact_Icc
  obtain ⟨M, hM⟩ := (hSc.prod hK).exists_bound_of_continuousOn hgc
  have hi : IntegrableOn (fun _ : ℝ => M) K :=
    continuousOn_const.integrableOn_compact hK
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume.restrict K) := by
    filter_upwards [hn] with s h
    exact (va_slice_cont hf (hs h)).aestronglyMeasurable hK.measurableSet
  have hb : ∀ᵐ r ∂volume.restrict K, ∀ s ∈ S, ‖g s r‖ ≤ M :=
    ae_restrict_of_forall_mem hK.measurableSet
      (fun r hr s h => hM (s, r) ⟨h, hr⟩)
  have hd' : ∀ᵐ r ∂volume.restrict K, ∀ s ∈ S,
      HasDerivAt (fun x => f x r) (g s r) s :=
    ae_restrict_of_forall_mem hK.measurableSet
      (fun r hr s h => hd s (hs h) r hr)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => M) hn hm
    ((va_slice_cont hf ht).integrableOn_compact hK)
    ((va_slice_cont hg ht).aestronglyMeasurable hK.measurableSet)
    hb hi hd').2

private lemma va_pairing_positive (F : ModalLinearFlow)
    {ν k T t : ℝ} {R₀ ψ : ℝ → ℂ} {ζ : ℝ → ℝ}
    (hν : 0 < ν) (hk : k ≠ 0) (ht : 0 < t) (htT : t ≤ T)
    (hR₀ : IsRadialCore R₀) (hψ : IsRadialCore ψ) (hζ : IsRealRadialCore ζ) :
    va_pairing F ν k T R₀ ψ ζ t =
      ∫ r in tsupport ζ, radDk k (F.solR ν k R₀ t) r *
        ((ζ r : ℂ) * F.adjP ν k ψ (T - t) r) * (r : ℂ) := by
  have hP : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (F.adjP ν k ψ (T - t)) r := by
    intro r hr
    rcases htT.eq_or_lt with he | hlt
    · rw [← he, sub_self]
      have heq : F.adjP ν k ψ 0 =ᶠ[𝓝 r] ψ := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
        exact F.adjP_zero_time hν hk hψ x hx
      exact hψ.1.contDiffAt.congr_of_eventuallyEq heq
    · have hsm : ContDiffOn ℝ ∞ (Function.uncurry (F.adjP ν k ψ))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
        (F.adjP_smooth hν hk hψ).mono (fun _ h => ⟨le_of_lt h.1, h.2⟩)
      exact va_radial_smooth hsm (sub_pos.mpr hlt) hr
  unfold va_pairing
  rw [va_symm (fun r hr => va_radial_smooth (F.solR_smooth hν hk hR₀) ht hr)
    (va_cut_core hζ hP)]
  exact va_pair_cut hζ _ _

private lemma va_delta_integrable {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ioo (0 : ℝ) 1))
    (hg : ContinuousOn g (Set.Ioo (0 : ℝ) 1))
    (hi : IntegrableOn (fun r => ‖f r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1))
    (hj : IntegrableOn (fun r => ‖g r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun r => ‖f r - g r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun r => ‖f r - g r‖ ^ 2 * r)
      (Set.Ioo (0 : ℝ) 1) := ((hf.sub hg).norm.pow 2).mul continuousOn_id
  apply Integrable.mono' ((hi.add hj).const_mul (2 : ℝ))
    (hc.aestronglyMeasurable measurableSet_Ioo)
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro r hr
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f r) (g r)) 2
  have hb : ‖f r - g r‖ ^ 2 ≤ 2 * (‖f r‖ ^ 2 + ‖g r‖ ^ 2) := by
    nlinarith [sq_nonneg (‖f r‖ - ‖g r‖)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hr.1.le)]
  change _ ≤ 2 * (‖f r‖ ^ 2 * r + ‖g r‖ ^ 2 * r)
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb hr.1.le

private lemma va_small_pair {K : Set ℝ} {f g : ℝ → ℂ} {M m : ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Set.Ioo (0 : ℝ) 1)
    (hi : IntegrableOn (fun r => ‖f r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1))
    (hg : ∀ r ∈ K, ‖g r‖ ≤ M)
    (hm : 0 < m) (hfm : radL2 f ≤ m) :
    ‖∫ r in K, f r * g r * (r : ℂ)‖ ≤
      m * (1 + ∫ r in K, M ^ 2 * r) := by
  let A := fun r : ℝ => ‖f r‖ ^ 2 * r
  let B := fun r : ℝ => M ^ 2 * r
  have hiA : IntegrableOn A K := hi.mono_set hsub
  have hiB : IntegrableOn B K :=
    (show Continuous B by unfold B; fun_prop).continuousOn.integrableOn_compact hK
  have hA : (∫ r in K, A r) ≤ m ^ 2 := by
    have hmono : (∫ r in K, A r) ≤ radL2Sq f := by
      apply integral_mono_measure (Measure.restrict_mono hsub le_rfl) _ hi
      exact ae_restrict_of_forall_mem measurableSet_Ioo
        (fun r hr => mul_nonneg (sq_nonneg _) hr.1.le)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfm 2
    rw [Real.sq_sqrt (va_L_nonneg f)] at hsq
    exact hmono.trans hsq
  have hpoint : ∀ r ∈ K,
      m * ‖f r * g r * (r : ℂ)‖ ≤ A r + m ^ 2 * B r := by
    intro r hr
    have hr0 := (hsub hr).1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hb : m * (‖f r‖ * ‖g r‖) ≤ ‖f r‖ ^ 2 + m ^ 2 * M ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_left (hg r hr)
        (mul_nonneg hm.le (norm_nonneg (f r)))
      nlinarith [sq_nonneg (‖f r‖ - m * M), sq_nonneg ‖f r‖,
        sq_nonneg (m * M)]
    calc
      _ = (m * (‖f r‖ * ‖g r‖)) * r := by ring
      _ ≤ (‖f r‖ ^ 2 + m ^ 2 * M ^ 2) * r :=
        mul_le_mul_of_nonneg_right hb hr0.le
      _ = _ := by unfold A B; ring
  have hnorm : (∫ r in K, m * ‖f r * g r * (r : ℂ)‖) ≤
      ∫ r in K, A r + m ^ 2 * B r := by
    by_cases hi' : IntegrableOn (fun r => m * ‖f r * g r * (r : ℂ)‖) K
    · exact integral_mono_ae hi' (hiA.add (hiB.const_mul (m ^ 2)))
        (ae_restrict_of_forall_mem hK.measurableSet hpoint)
    · rw [integral_undef hi']
      apply integral_nonneg_of_ae
      apply ae_restrict_of_forall_mem hK.measurableSet
      intro r hr
      exact (mul_nonneg hm.le (norm_nonneg _)).trans (hpoint r hr)
  rw [integral_const_mul, integral_add hiA (hiB.const_mul (m ^ 2)),
    integral_const_mul] at hnorm
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ ≤ m * ∫ r in K, ‖f r * g r * (r : ℂ)‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hm.le
    _ ≤ (∫ r in K, A r) + m ^ 2 * (∫ r in K, B r) := hnorm
    _ ≤ m ^ 2 + m ^ 2 * (∫ r in K, B r) := add_le_add hA le_rfl
    _ = _ := by unfold B; ring

private lemma va_pairing_zero_cont (F : ModalLinearFlow)
    {ν k T : ℝ} {R₀ ψ : ℝ → ℂ} {ζ : ℝ → ℝ}
    (hν : 0 < ν) (hk : k ≠ 0) (hT : 0 < T)
    (hR₀ : IsRadialCore R₀) (hψ : IsRadialCore ψ) (hζ : IsRealRadialCore ζ) :
    ContinuousWithinAt (va_pairing F ν k T R₀ ψ ζ) (Set.Icc (0 : ℝ) T) 0 := by
  let R := F.solR ν k R₀
  let P := F.adjP ν k ψ
  let K := tsupport ζ
  let S := Set.Icc (0 : ℝ) (T / 2)
  let G := va_pairing F ν k T R₀ ψ ζ
  let D := fun t => radDk k (fun r => (ζ r : ℂ) * P (T - t) r)
  let H := fun t => ∫ r in K, R₀ r * D t r * (r : ℂ)
  have hK : IsCompact K := hζ.2.1
  have hsub : K ⊆ Set.Ioo (0 : ℝ) 1 := hζ.2.2
  have hS : IsCompact S := isCompact_Icc
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, by linarith⟩
  have hp : ContDiffOn ℝ ∞ (Function.uncurry P)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (F.adjP_smooth hν hk hψ).mono (fun _ h => ⟨le_of_lt h.1, h.2⟩)
  have hD : ContinuousOn (Function.uncurry D) (S ×ˢ K) := by
    exact va_backward (T := T) (va_joint_D k (va_joint_cut hζ hp))
      (fun t ht => show 0 < T - t by linarith [ht.2]) hsub
  obtain ⟨M, hM⟩ := (hS.prod hK).exists_bound_of_continuousOn hD
  have hH : ContinuousOn H S := by
    have hc₀ : Continuous (fun x : ℝ × ℝ => R₀ x.2) :=
      hR₀.1.continuous.comp continuous_snd
    have hc₁ : Continuous (fun x : ℝ × ℝ => (x.2 : ℂ)) := by fun_prop
    exact va_compact_integral_cont
      (f := fun t r => R₀ r * D t r * (r : ℂ)) hS hK
      ((hc₀.continuousOn.mul hD).mul hc₁.continuousOn)
  have hGeq : ∀ t, G t = ∫ r in K, R t r * D t r * (r : ℂ) :=
    fun t => va_pair_cut_D hζ _ _ _
  have he0 : G 0 = H 0 := by
    rw [hGeq]
    unfold H
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with r hr
    have he : R 0 r = R₀ r := F.solR_zero_time hν hk hR₀ r (hsub hr)
    rw [he]
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ S := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < T / 2 by linarith))]
      with t ht ht'
    exact ⟨le_of_lt ht, le_of_lt ht'⟩
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[S] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnear)
  have hHlim : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (H 0)) :=
    (hH 0 h0).mono_left hle
  let δ := fun t r => R t r - R₀ r
  let m := fun t => radL2 (δ t) + t
  have hmlim : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have htt : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using (F.solR_tendsto_zero hν hk hR₀).add htt
  have hi₀ : IntegrableOn (fun r => ‖R₀ r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun r => ‖R₀ r‖ ^ 2 * r) :=
      (hR₀.1.continuous.norm.pow 2).mul continuous_id
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set Ioo_subset_Icc_self
  have hlim : Tendsto (fun t => G t - H t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbound : Tendsto (fun t => m t * (1 + ∫ r in K, M ^ 2 * r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using
        hmlim.mul_const (1 + ∫ r in K, M ^ 2 * r)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hnear, self_mem_nhdsWithin] with t ht ht'
    have ht0 : 0 < t := ht'
    have hcR : ContinuousOn (R t) (Set.Ioo (0 : ℝ) 1) := by
      intro r hr
      exact (va_radial_smooth (F.solR_smooth hν hk hR₀) ht0 hr).continuousAt.continuousWithinAt
    have hcD := va_slice_cont hD ht
    have hcr : ContinuousOn (fun r : ℝ => (r : ℂ)) K :=
      Complex.continuous_ofReal.continuousOn
    have hi₁ : IntegrableOn (fun r => R t r * D t r * (r : ℂ)) K :=
      (((hcR.mono hsub).mul hcD).mul hcr).integrableOn_compact hK
    have hi₂ : IntegrableOn (fun r => R₀ r * D t r * (r : ℂ)) K :=
      ((hR₀.1.continuous.continuousOn.mul hcD).mul hcr).integrableOn_compact hK
    have hiδ : IntegrableOn (fun r => ‖δ t r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) :=
      va_delta_integrable hcR hR₀.1.continuous.continuousOn
        (F.sol_slice_integrable hν hk hR₀ t ht0.le).1 hi₀
    have hm : 0 < m t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ht0
    have he : G t - H t = ∫ r in K, δ t r * D t r * (r : ℂ) := by
      rw [hGeq]
      unfold H
      rw [← integral_sub hi₁ hi₂]
      apply integral_congr_ae
      filter_upwards with r
      simp only [δ, sub_mul]
    rw [he]
    exact va_small_pair hK hsub hiδ (fun r hr => hM (t, r) ⟨ht, hr⟩)
      hm (le_add_of_nonneg_right ht0.le)
  have hright : ContinuousWithinAt G (Set.Ioi (0 : ℝ)) 0 := by
    change Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0))
    rw [he0]
    simpa only [sub_add_cancel, zero_add] using hlim.add hHlim
  change ContinuousWithinAt G (Set.Icc (0 : ℝ) T) 0
  rw [Metric.continuousWithinAt_iff] at hright ⊢
  intro ε hε
  obtain ⟨δ₀, hd, hb⟩ := hright ε hε
  refine ⟨δ₀, hd, ?_⟩
  intro x hx hxδ
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, dist_self]
    exact hε
  · exact hb h hxδ

private lemma va_pairing_cont_deriv (F : ModalLinearFlow)
    {ν k T : ℝ} {R₀ ψ : ℝ → ℂ} {ζ : ℝ → ℝ}
    (hν : 0 < ν) (hk : k ≠ 0) (hT : 0 < T)
    (hR₀ : IsRadialCore R₀) (hψ : IsRadialCore ψ) (hζ : IsRealRadialCore ζ) :
    ContinuousOn (va_pairing F ν k T R₀ ψ ζ) (Set.Icc (0 : ℝ) T) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (va_pairing F ν k T R₀ ψ ζ)
        ((ν : ℂ) * radPair (radDk k (F.solR ν k R₀ t))
          (va_comm ζ (F.adjP ν k ψ (T - t)))) t := by
  let R := F.solR ν k R₀
  let P := F.adjP ν k ψ
  let q := fun t => radDk k (R t)
  let K := tsupport ζ
  let S := Set.Ioo (0 : ℝ) T
  let G := va_pairing F ν k T R₀ ψ ζ
  let J := fun t r => q t r * ((ζ r : ℂ) * P (T - t) r) * (r : ℂ)
  let A := fun t r =>
    radDk k (q t) r * ((ζ r : ℂ) * P (T - t) r) * (r : ℂ)
  let B := fun t r =>
    q t r * ((ζ r : ℂ) * radDk k (P (T - t)) r) * (r : ℂ)
  let V := fun t r => (ν : ℂ) * (A t r - B t r)
  have hK : IsCompact K := hζ.2.1
  have hsub : K ⊆ Set.Ioo (0 : ℝ) 1 := hζ.2.2
  have hR := F.solR_smooth hν hk hR₀
  have hP : ContDiffOn ℝ ∞ (Function.uncurry P)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := F.adjP_smooth hν hk hψ
  have hP' : ContDiffOn ℝ ∞ (Function.uncurry P)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    hP.mono (fun _ h => ⟨le_of_lt h.1, h.2⟩)
  have hq : ContDiffOn ℝ ∞ (Function.uncurry q)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := va_joint_D k hR
  have hz : Continuous (fun x : ℝ × ℝ => (ζ x.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (hζ.1.continuous.comp continuous_snd)
  have hr : Continuous (fun x : ℝ × ℝ => (x.2 : ℂ)) := by fun_prop
  have hJ : ∀ U : Set ℝ, (∀ t ∈ U, 0 < t) → (∀ t ∈ U, t ≤ T) →
      ContinuousOn (Function.uncurry J) (U ×ˢ K) := by
    intro U hu hu'
    have hcq := va_forward hq hu hsub
    have hcp := va_backward (T := T) (S := U) hP
      (fun t ht => sub_nonneg.mpr (hu' t ht)) hsub
    exact (hcq.mul (hz.continuousOn.mul hcp)).mul hr.continuousOn
  have he : ∀ t, 0 < t → t ≤ T → G t = ∫ r in K, J t r := by
    intro t ht ht'
    exact va_pairing_positive F hν hk ht ht' hR₀ hψ hζ
  constructor
  · intro t ht
    rcases ht.1.eq_or_lt with ht0 | ht0
    · rw [← ht0]
      exact va_pairing_zero_cont F hν hk hT hR₀ hψ hζ
    · let U := Set.Icc (t / 2) T
      have hu : ∀ s ∈ U, 0 < s := by
        intro s hs
        linarith [hs.1]
      have hu' : ∀ s ∈ U, s ≤ T := fun _ hs => hs.2
      have htu : t ∈ U := ⟨by linarith, ht.2⟩
      have hc : ContinuousOn G U := by
        apply (va_compact_integral_cont (f := J)
          (show IsCompact U from isCompact_Icc) hK (hJ U hu hu')).congr
        intro s hs
        exact he s (hu s hs) (hu' s hs)
      have hn : U ∈ 𝓝[Set.Icc (0 : ℝ) T] t := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds
            (lt_mem_nhds (show t / 2 < t by linarith))] with s hs hs'
        exact ⟨le_of_lt hs', hs.2⟩
      have hl : 𝓝[Set.Icc (0 : ℝ) T] t ≤ 𝓝[U] t :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hn)
      exact (hc t htu).mono_left hl
  · have hs : ∀ t ∈ S, 0 < t := fun _ ht => ht.1
    have hs' : ∀ t ∈ S, T - t ∈ Set.Ioi (0 : ℝ) :=
      fun _ ht => sub_pos.mpr ht.2
    have hcq := va_forward hq hs hsub
    have hcp := va_backward (T := T) hP' hs' hsub
    have hcdq := va_forward (va_joint_D k hq) hs hsub
    have hcdp := va_backward (T := T) (va_joint_D k hP') hs' hsub
    have hcA : ContinuousOn (Function.uncurry A) (S ×ˢ K) :=
      (hcdq.mul (hz.continuousOn.mul hcp)).mul hr.continuousOn
    have hcB : ContinuousOn (Function.uncurry B) (S ×ˢ K) :=
      (hcq.mul (hz.continuousOn.mul hcdp)).mul hr.continuousOn
    have hcV : ContinuousOn (Function.uncurry V) (S ×ˢ K) :=
      continuousOn_const.mul (hcA.sub hcB)
    have hd : ∀ s ∈ S, ∀ r ∈ K,
        HasDerivAt (fun x => J x r) (V s r) s := by
      intro s hs₀ r hr₀
      have hs₁ := hs s hs₀
      have hs₂ : 0 < T - s := hs' s hs₀
      have hr₁ := hsub hr₀
      have hqt : HasDerivAt (fun x => q x r)
          ((ν : ℂ) * radDk k (q s) r -
            Complex.I * (radBaseB k r : ℂ) * q s r) s := by
        have hh := va_has_deriv (va_time_smooth hq hs₁ hr₁)
        have heq : deriv (fun x => q x r) s =
            (ν : ℂ) * radDk k (q s) r -
              Complex.I * (radBaseB k r : ℂ) * q s r :=
          (sol_vorticity_eq F hν hk hR₀ hs₁ hr₁).2
        rw [heq] at hh
        exact hh
      have hpt : HasDerivAt (fun x => P (T - x) r)
          (-((ν : ℂ) * radDk k (P (T - s)) r -
            Complex.I * (radBaseB k r : ℂ) * P (T - s) r)) s := by
        have hh := va_has_deriv (va_time_smooth hP' hs₂ hr₁)
        have heq : deriv (fun x => P x r) (T - s) =
            (ν : ℂ) * radDk k (P (T - s)) r -
              Complex.I * (radBaseB k r : ℂ) * P (T - s) r :=
          F.adjP_pde hν hk hψ (T - s) hs₂ r hr₁
        rw [heq] at hh
        have hpath : HasDerivAt (fun x : ℝ => T - x) (-1) s := by
          simpa only [Pi.sub_apply, zero_sub] using!
            (hasDerivAt_const s T).sub (hasDerivAt_id' s)
        simpa only [Function.comp_def, neg_smul, one_smul] using hh.scomp s hpath
      have hh := (hqt.mul (hpt.const_mul (ζ r : ℂ))).mul_const (r : ℂ)
      convert hh using 1
      simp only [V, A, B]
      ring
    intro t ht
    have hder := va_compact_integral_deriv (f := J) (g := V) hK ht
      (hJ S hs (fun _ h => h.2.le)) hcV hd
    have heq : G =ᶠ[𝓝 t] (fun s => ∫ r in K, J s r) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs₀
      exact he s hs₀.1 hs₀.2.le
    have hder' := hder.congr_of_eventuallyEq heq
    let p := P (T - t)
    let u := fun r => (ζ r : ℂ) * p r
    let C := fun r => q t r * radDk k u r * (r : ℂ)
    have ht' : 0 < T - t := sub_pos.mpr ht.2
    have hp : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ p r :=
      fun _ h => va_radial_smooth hP' ht' h
    have hu : IsRadialCore u := va_cut_core hζ hp
    have hiA : IntegrableOn (A t) K volume :=
      (va_slice_cont hcA ht).integrableOn_compact hK
    have hiB : IntegrableOn (B t) K volume :=
      (va_slice_cont hcB ht).integrableOn_compact hK
    have hiC : IntegrableOn C K := by
      have hdu := va_joint_D k (va_joint_cut hζ hP')
      have hcu : ContinuousOn (radDk k u) K :=
        (va_slice_cont hdu.continuousOn ht').mono hsub
      have hcr : ContinuousOn (fun r : ℝ => (r : ℂ)) K :=
        Complex.continuous_ofReal.continuousOn
      exact (((va_slice_cont (f := q) (S := S) (K := K) hcq ht).mul hcu).mul hcr).integrableOn_compact hK
    have hswap : (∫ r in K, A t r) = ∫ r in K, C r := by
      calc
        _ = radPair (radDk k (q t)) u := (va_pair_cut hζ _ _).symm
        _ = radPair (q t) (radDk k u) :=
          (va_symm (fun r hr₀ => va_radial_smooth hq ht.1 hr₀) hu).symm
        _ = _ := va_pair_cut_D hζ _ _ _
    have hcomm : radPair (q t) (va_comm ζ p) =
        ∫ r in K, q t r * va_comm ζ p r * (r : ℂ) := by
      apply va_restrict hK hsub
      intro r hr₀
      have h₁ : r ∉ tsupport (deriv ζ) :=
        fun h => hr₀ (tsupport_deriv_subset h)
      have h₂ : deriv ζ r = 0 := deriv_of_notMem_tsupport hr₀
      have h₃ : deriv (deriv ζ) r = 0 := deriv_of_notMem_tsupport h₁
      simp [va_comm, h₂, h₃]
    have hval : (∫ r in K, V t r) =
        (ν : ℂ) * radPair (q t) (va_comm ζ p) := by
      unfold V
      rw [integral_const_mul, integral_sub hiA hiB, hswap, ← integral_sub hiC hiB,
        hcomm]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with r hr₀
      change q t r * radDk k (fun x => (ζ x : ℂ) * p x) r * (r : ℂ) -
        q t r * ((ζ r : ℂ) * radDk k p r) * (r : ℂ) =
          q t r * va_comm ζ p r * (r : ℂ)
      rw [va_D_product hζ (hsub hr₀) hp]
      ring
    rw [hval] at hder'
    exact hder'

private lemma va_pairing_endpoints (F : ModalLinearFlow)
    {ν k T : ℝ} {R₀ ψ : ℝ → ℂ} {ζ : ℝ → ℝ}
    (hν : 0 < ν) (hk : k ≠ 0)
    (hR₀ : IsRadialCore R₀) (hψ : IsRadialCore ψ)
    (hζ_one : ∃ U : Set ℝ, IsOpen U ∧ tsupport ψ ⊆ U ∧ ∀ r ∈ U, ζ r = 1) :
    va_pairing F ν k T R₀ ψ ζ T =
      radPair (F.solR ν k R₀ T) (radDk k ψ) ∧
    va_pairing F ν k T R₀ ψ ζ 0 =
      radPair R₀ (radDk k (fun r => (ζ r : ℂ) * F.adjP ν k ψ T r)) := by
  obtain ⟨U, _, hU, hζU⟩ := hζ_one
  constructor
  · unfold va_pairing radPair
    rw [sub_self]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have he : (fun x => (ζ x : ℂ) * F.adjP ν k ψ 0 x) =ᶠ[𝓝 r] ψ := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      rw [F.adjP_zero_time hν hk hψ x hx]
      by_cases h : ψ x = 0
      · simp [h]
      · rw [hζU x (hU (subset_tsupport ψ h))]
        simp
    rw [va_Dk_congr (k := k) he]
  · unfold va_pairing radPair
    rw [sub_zero]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [F.solR_zero_time hν hk hR₀ r hr]

private lemma va_change_bound {G : ℝ → ℂ} {B : ℝ → ℝ} {m T : ℝ}
    (hT : 0 ≤ T) (hm : 0 < m)
    (hc : ContinuousOn G (Set.Icc (0 : ℝ) T))
    (hi : IntervalIntegrable B volume 0 T)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ G t ∧ m * ‖deriv G t‖ ≤ B t) :
    m * ‖G T - G 0‖ ≤ ∫ t in (0 : ℝ)..T, B t := by
  have hiG : IntervalIntegrable (deriv G) volume 0 T := by
    apply va_deriv_integrable hT (hi.const_mul m⁻¹)
    intro t ht
    exact (le_inv_mul_iff₀ hm).mpr (hd t ht).2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc
    (fun t ht => (hd t ht).1.hasDerivAt) hiG
  have hi' : IntervalIntegrable (fun t => m * ‖deriv G t‖) volume 0 T :=
    hiG.norm.const_mul _
  have hb := va_time_mono hT hi' hi (fun t ht => (hd t ht).2)
  rw [intervalIntegral.integral_const_mul] at hb
  rw [← hFTC]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) hb
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact norm_integral_le_integral_norm _

private lemma va_optimize {x A B D : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A)
    (hB : 0 < B) (hD : 0 < D)
    (h : ∀ m > 0, m * x ≤ D * (A ^ 2 + m ^ 2 * B ^ 2)) :
    x ≤ 2 * D * A * B := by
  by_cases hx0 : x = 0
  · rw [hx0]
    positivity
  have hx' := lt_of_le_of_ne hx (Ne.symm hx0)
  have hh := h (x / (2 * D * B ^ 2)) (by positivity)
  have hsq : x ^ 2 ≤ (2 * D * A * B) ^ 2 := by
    field_simp at hh
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma va_localized_bound (F : ModalLinearFlow)
    {ν k T α d₀ L C : ℝ} {R₀ ψ : ℝ → ℂ} {ζ d : ℝ → ℝ}
    (hν : 0 < ν) (hk : k ≠ 0) (hT : 0 < T)
    (hR₀ : IsRadialCore R₀) (hψ : IsRadialCore ψ) (hζ : IsRealRadialCore ζ)
    (hζ_one : ∃ U : Set ℝ, IsOpen U ∧ tsupport ψ ⊆ U ∧ ∀ r ∈ U, ζ r = 1)
    (hα : 0 < α) (hd : ContDiff ℝ ∞ d)
    (hd0 : ∀ r ∈ tsupport ψ, d r = 0)
    (hd' : ∀ r, |deriv d r| ≤ 1)
    (hsep : ∀ r ∈ tsupport (deriv ζ), d₀ ≤ d r)
    (hM : ∃ M, ∀ r ∈ Set.Ioo (0 : ℝ) 1, d r ≤ M)
    (hL : 0 < L)
    (hζb : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      |deriv ζ r| ≤ L ∧ |deriv (deriv ζ) r| ≤ L)
    (hC : 0 < C)
    (hQ : Real.sqrt ν *
      Real.sqrt (∫ t in (0 : ℝ)..T, radL2Sq (radDk k (F.solR ν k R₀ t))) ≤
        C * Real.exp T * modalHk R₀ (modalZ k R₀)) :
    ‖radPair (F.solR ν k R₀ T) (radDk k ψ) -
      radPair R₀ (radDk k (fun r => (ζ r : ℂ) * F.adjP ν k ψ T r))‖ ≤
      (8 * L * C * (radL2 ψ + 1)) *
        Real.exp (T + 2 * ν * α ^ 2 * T - α * d₀) *
        modalHk R₀ (modalZ k R₀) := by
  let G := va_pairing F ν k T R₀ ψ ζ
  let P := F.adjP ν k ψ
  let Y := fun t => va_weighted α d (P t)
  let W := fun t => va_W k α (Y t)
  let Q := fun t => radL2Sq (radDk k (F.solR ν k R₀ t))
  let D := 4 * L * Real.exp (-(α * d₀))
  let A := C * Real.exp T * modalHk R₀ (modalZ k R₀)
  let B := Real.exp (2 * ν * α ^ 2 * T) * (radL2 ψ + 1)
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 ≤ A := by unfold A modalHk; positivity
  have hB : 0 < B := by unfold B radL2; positivity
  obtain ⟨hcont, hder⟩ := va_pairing_cont_deriv F hν hk hT hR₀ hψ hζ
  obtain ⟨heT, he0⟩ := va_pairing_endpoints (T := T) F hν hk hR₀ hψ hζ_one
  have hiQ : IntervalIntegrable Q volume 0 T :=
    (F.sol_time_integrable hν hk hT.le hR₀).2
  have hQ0 : 0 ≤ ∫ t in (0 : ℝ)..T, Q t :=
    intervalIntegral.integral_nonneg hT.le (fun _ _ => va_L_nonneg _)
  have hQA : ν * (∫ t in (0 : ℝ)..T, Q t) ≤ A ^ 2 := by
    have hh := pow_le_pow_left₀
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hQ 2
    rw [mul_pow, Real.sq_sqrt hν.le, Real.sq_sqrt hQ0] at hh
    exact hh
  obtain ⟨hiW, hW⟩ := va_weighted_growth F hν hk hT.le hψ hα hd hd0 hd' hM
  have hW0 : 0 ≤ ∫ t in (0 : ℝ)..T, W t := by
    apply intervalIntegral.integral_nonneg hT.le
    intro t _
    exact add_nonneg (va_V_nonneg _ _) (mul_nonneg (sq_nonneg _) (va_L_nonneg _))
  have hWB : ν * (∫ t in (0 : ℝ)..T, W t) ≤ B ^ 2 := by
    have hrad : radL2Sq ψ ≤ (radL2 ψ + 1) ^ 2 := by
      unfold radL2
      nlinarith [Real.sq_sqrt (va_L_nonneg ψ), Real.sqrt_nonneg (radL2Sq ψ)]
    have he : Real.exp (4 * ν * α ^ 2 * T) =
        Real.exp (2 * ν * α ^ 2 * T) ^ 2 := by
      rw [show 4 * ν * α ^ 2 * T =
        2 * ν * α ^ 2 * T + 2 * ν * α ^ 2 * T by ring, Real.exp_add,
        sq (Real.exp (2 * ν * α ^ 2 * T))]
    calc
      _ ≤ 2 * ν * (∫ t in (0 : ℝ)..T, W t) := by
        nlinarith [mul_nonneg hν.le hW0]
      _ ≤ Real.exp (4 * ν * α ^ 2 * T) * radL2Sq ψ := hW
      _ ≤ Real.exp (4 * ν * α ^ 2 * T) * (radL2 ψ + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hrad (Real.exp_pos _).le
      _ = B ^ 2 := by rw [he]; unfold B; ring
  have hiWr : IntervalIntegrable (fun t => W (T - t)) volume 0 T := by
    change IntervalIntegrable W volume 0 T at hiW
    simpa using (hiW.comp_sub_left T).symm
  have heWr : (∫ t in (0 : ℝ)..T, W (T - t)) =
      ∫ t in (0 : ℝ)..T, W t := by
    rw [intervalIntegral.integral_comp_sub_left]
    simp
  obtain ⟨hw, hwpos, hwb⟩ := va_weight_bounds hd hd' hM hα
  have hweight := F.adjP_weighted_integrable hν hk hT.le hψ hw hwpos hwb
  have hsm : ContDiffOn ℝ ∞ (Function.uncurry P)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
    apply (F.adjP_smooth hν hk hψ).mono
    intro x hx
    exact ⟨le_of_lt hx.1, hx.2⟩
  have hall : ∀ m > 0, m * ‖G T - G 0‖ ≤ D * (A ^ 2 + m ^ 2 * B ^ 2) := by
    intro m hm
    let H := fun t => ν * D * (Q t + m ^ 2 * W (T - t))
    have hiH : IntervalIntegrable H volume 0 T :=
      (hiQ.add (hiWr.const_mul (m ^ 2))).const_mul _
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) T,
        DifferentiableAt ℝ G t ∧ m * ‖deriv G t‖ ≤ H t := by
      intro t ht
      have ht' : 0 < T - t := sub_pos.mpr ht.2
      have hs : T - t ∈ Set.Icc (0 : ℝ) T :=
        ⟨ht'.le, sub_le_self _ ht.1.le⟩
      have hq := (va_q_slice F hν hk hR₀ ht.1).1
      obtain ⟨hwL, hwV⟩ := hweight.1 (T - t) hs
      have hp := va_comm_pair hd hd' hsep hα hL hm hζb
        (fun r hr => va_radial_smooth hsm ht' hr) hq hwL hwV
      have hh := hder t ht
      refine ⟨hh.differentiableAt, ?_⟩
      unfold G
      rw [hh.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
      change m * (ν * ‖radPair (radDk k (F.solR ν k R₀ t))
        (va_comm ζ (P (T - t)))‖) ≤ ν * D * (Q t + m ^ 2 * W (T - t))
      rw [mul_left_comm m ν, mul_assoc ν D]
      exact mul_le_mul_of_nonneg_left hp hν.le
    have hh := va_change_bound hT.le hm hcont hiH hdiff
    unfold H at hh
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hiQ (hiWr.const_mul (m ^ 2)),
      intervalIntegral.integral_const_mul, heWr] at hh
    calc
      _ ≤ ν * D * ((∫ t in (0 : ℝ)..T, Q t) +
          m ^ 2 * (∫ t in (0 : ℝ)..T, W t)) := hh
      _ = D * (ν * (∫ t in (0 : ℝ)..T, Q t) +
          m ^ 2 * (ν * (∫ t in (0 : ℝ)..T, W t))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add hQA (mul_le_mul_of_nonneg_left hWB (sq_nonneg _))) hD.le
  have hopt := va_optimize (norm_nonneg _) hA hB hD hall
  rw [← heT, ← he0]
  refine hopt.trans_eq ?_
  unfold A B D
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
  ring

private lemma va_small_parameter {a₁ d₀ : ℝ} (ha₁ : 0 < a₁) (hd₀ : 0 < d₀) :
    ∃ c > 0, ∃ ν₀ > 0, ∀ ν ∈ Set.Ioo (0 : ℝ) ν₀,
      ∀ a : ℝ, a ≤ a₁ →
      let h := ν ^ (1 / 3 : ℝ)
      ∃ α > 0,
        a / h + 2 * ν * α ^ 2 * (a / h) - α * d₀ ≤ -(c / h ^ 2) := by
  let c := d₀ ^ 2 / (16 * a₁)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, (c / a₁) ^ 3, by positivity, ?_⟩
  intro ν hν a ha
  let h := ν ^ (1 / 3 : ℝ)
  have hν0 := hν.1
  have hh : 0 < h := Real.rpow_pos_of_pos hν0 _
  have hh3 : h ^ 3 = ν := by
    calc
      h ^ 3 = h ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = ν ^ ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) :=
        (Real.rpow_mul hν0.le _ _).symm
      _ = ν := by norm_num
  have hsmall : h ≤ c / a₁ := by
    by_contra hn
    have hh' : c / a₁ ≤ h := (not_le.mp hn).le
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ c / a₁) hh' 3
    rw [hh3] at hp
    exact (not_le.mpr hν.2) hp
  have hch : a₁ * h ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ ha₁).mp hsmall
  let α := d₀ / (4 * a₁ * h ^ 2)
  have hα : 0 < α := by unfold α; positivity
  refine ⟨α, hα, ?_⟩
  change a / h + 2 * ν * α ^ 2 * (a / h) - α * d₀ ≤ -(c / h ^ 2)
  have hadiv := div_le_div_of_nonneg_right ha hh.le
  calc
    _ ≤ a₁ / h + 2 * ν * α ^ 2 * (a₁ / h) - α * d₀ := by
      apply sub_le_sub_right
      exact add_le_add hadiv (mul_le_mul_of_nonneg_left hadiv (by positivity))
    _ = (a₁ * h - 2 * c) / h ^ 2 := by
      rw [← hh3]
      unfold α c
      field_simp; ring
    _ ≤ -(c / h ^ 2) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Proof of **Lemma 2.1** (`\label{cut}`, `(2.3)`). -/
theorem lemma_2_1_localized_adjoint_proof (F : ModalLinearFlow)
    {ψ : ℝ → ℂ} {ζ : ℝ → ℝ}
    (hψ : IsRadialCore ψ) (hζ : IsRealRadialCore ζ)
    (hζ_one : ∃ U : Set ℝ, IsOpen U ∧ tsupport ψ ⊆ U ∧ ∀ r ∈ U, ζ r = 1)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0 : ℝ) ∉ K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) :
    ∃ c > 0, ∃ C > 0, ∃ ν₀ > 0,
      ∀ ν ∈ Set.Ioo (0 : ℝ) ν₀, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁,
      ∀ R₀ : ℝ → ℂ, IsRadialCore R₀ →
        let h := ν ^ (1 / 3 : ℝ)
        ‖radPair (F.solR ν k R₀ (a / h)) (radDk k ψ) -
          radPair R₀ (radDk k (fun r => (ζ r : ℂ) * F.adjP ν k ψ (a / h) r))‖ ≤
          C * Real.exp (-(c / h ^ 2)) * modalHk R₀ (modalZ k R₀) := by
  obtain ⟨d, d₀, hd₀, hd, _, hd0, hd', hsep, hM⟩ :=
    exists_smooth_distance hψ hζ hζ_one
  obtain ⟨L, hL, hζb⟩ := va_cutoff_bounds hζ
  obtain ⟨C, hC, henergy⟩ := sol_energy_inequality F hK hK0
  obtain ⟨c, hc, ν₀, hν₀, hsmall⟩ :=
    va_small_parameter (ha₀.trans_le ha) hd₀
  have hconst : 0 < 8 * L * C * (radL2 ψ + 1) := by
    unfold radL2
    positivity
  refine ⟨c, hc, 8 * L * C * (radL2 ψ + 1), hconst, ν₀, hν₀, ?_⟩
  intro ν hν k hkK a ha' R₀ hR₀
  let h := ν ^ (1 / 3 : ℝ)
  have hh : 0 < h := Real.rpow_pos_of_pos hν.1 _
  have ha'₀ : 0 < a := ha₀.trans_le ha'.1
  have hT : 0 < a / h := div_pos ha'₀ hh
  have hk : k ≠ 0 := by
    intro he
    exact hK0 (he ▸ hkK)
  obtain ⟨α, hα, hsmall'⟩ := hsmall ν hν a ha'.2
  have hQ := (henergy hν.1 hkK hT.le hR₀).2
  have hbound := va_localized_bound F hν.1 hk hT hR₀ hψ hζ hζ_one
    hα hd hd0 hd' hsep hM hL hζb hC hQ
  refine hbound.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsmall') hconst.le

end PipeRadialGrowth
