-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipeRadialGrowth.Defs.Core
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial core space `C^∞_c(0, 1)`, kinetic-to-form identity `(1.3)`, exact dual norm, and cutoffs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PipeRadialGrowth

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace Convolution

/-- Underlying `ContDiffBump` for `coreBump`. -/
def coreBumpStruct : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Concrete nonnegative smooth compactly supported radial bump supported in `[1/4, 3/4] ⊂ (0, 1)`. -/
def coreBump (r : ℝ) : ℝ :=
  (coreBumpStruct : ℝ → ℝ) r

theorem coreBump_tsupport : tsupport coreBump ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have h : tsupport (coreBumpStruct : ℝ → ℝ) = Metric.closedBall (1 / 2 : ℝ) (1 / 4) :=
    coreBumpStruct.tsupport_eq
  rw [Real.closedBall_eq_Icc] at h
  have h1 : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
  have h2 : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
  rw [h1, h2] at h
  change tsupport (coreBumpStruct : ℝ → ℝ) ⊆ _
  rw [h]

theorem coreBump_isRealRadialCore : IsRealRadialCore coreBump := by
  refine ⟨coreBumpStruct.contDiff, coreBumpStruct.hasCompactSupport, ?_⟩
  intro r hr
  have h := coreBump_tsupport hr
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem coreBump_nonneg (r : ℝ) : 0 ≤ coreBump r :=
  coreBumpStruct.nonneg' r

theorem coreBump_pos_half : 0 < coreBump (1 / 2) := by
  have h : coreBump (1 / 2) = 1 :=
    coreBumpStruct.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 8))
  linarith

/-- Complex-valued radial core bump `coreBumpC r = (coreBump r : ℂ)`. -/
def coreBumpC (r : ℝ) : ℂ := (coreBump r : ℂ)

theorem coreBumpC_isRadialCore : IsRadialCore coreBumpC := by
  refine ⟨Complex.ofRealCLM.contDiff.comp coreBump_isRealRadialCore.1,
    coreBump_isRealRadialCore.2.1.comp_left Complex.ofReal_zero, ?_⟩
  exact (tsupport_comp_subset Complex.ofReal_zero _).trans coreBump_isRealRadialCore.2.2

/-- Any function with compact `tsupport ⊆ (0, 1)` vanishes outside some `[δ, 1 - δ]` with `0 < δ < 1/2`. -/
lemma exists_margin_of_tsupport_subset_Ioo {E : Type*} [Zero E] {f : ℝ → E}
    (hc : HasCompactSupport f) (hsub : tsupport f ⊆ Set.Ioo (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ tsupport f ⊆ Set.Icc δ (1 - δ) := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨a, ha, hmin⟩ := hc.isCompact.exists_isMinOn hne continuousOn_id
    obtain ⟨b, hb, hmax⟩ := hc.isCompact.exists_isMaxOn hne continuousOn_id
    have ha' : 0 < a ∧ a < 1 := hsub ha
    have hb' : 0 < b ∧ b < 1 := hsub hb
    have h1b : 0 < 1 - b := by linarith
    refine ⟨min (min a (1 - b)) (1 / 4), lt_min (lt_min ha'.1 h1b) (by norm_num), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · intro r hr
      have h1 : a ≤ r := hmin hr
      have h2 : r ≤ b := hmax hr
      constructor
      · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) h1
      · have : min (min a (1 - b)) (1 / 4) ≤ 1 - b :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    rw [hne]; exact Set.empty_subset _

lemma eq_zero_of_not_mem_tsupport {E : Type*} [Zero E] {f : ℝ → E} {r : ℝ}
    (hr : r ∉ tsupport f) : f r = 0 := by
  by_contra hne
  exact hr (subset_tsupport f (Function.mem_support.mpr hne))

lemma deriv_eq_zero_of_not_mem_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {r : ℝ} (hr : r ∉ tsupport f) : deriv f r = 0 := by
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hev : f =ᶠ[𝓝 r] fun _ => (0 : E) := by
    filter_upwards [hopen.mem_nhds hr] with y hy
    exact eq_zero_of_not_mem_tsupport hy
  rw [hev.deriv_eq, deriv_const]

lemma isRadialCore_deriv {R : ℝ → ℂ} (hR : IsRadialCore R) : IsRadialCore (deriv R) := by
  refine ⟨contDiffOn_univ.mp (hR.1.contDiffOn.deriv_of_isOpen isOpen_univ (by simp)),
    hR.2.1.deriv, (tsupport_deriv_subset (𝕜 := ℝ)).trans hR.2.2⟩

/-- A function vanishing outside `[δ, 1 - δ]` (with `0 < δ`) that is continuous on `(0, 1)`
is continuous on all of `ℝ`. -/
lemma continuous_of_continuousOn_Ioo_of_margin {E : Type*} [TopologicalSpace E] [Zero E]
    {g : ℝ → E} {δ : ℝ} (hδ0 : 0 < δ)
    (hcont : ContinuousOn g (Set.Ioo (0 : ℝ) 1))
    (hzero : ∀ r, r ∉ Set.Icc δ (1 - δ) → g r = 0) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
  · exact hcont.continuousAt (isOpen_Ioo.mem_nhds hr)
  · have hopen : IsOpen (Set.Icc δ (1 - δ))ᶜ := isClosed_Icc.isOpen_compl
    have hr' : r ∈ (Set.Icc δ (1 - δ))ᶜ := by
      intro hmem
      exact hr ⟨lt_of_lt_of_le hδ0 hmem.1, lt_of_le_of_lt hmem.2 (by linarith)⟩
    have hev : g =ᶠ[𝓝 r] fun _ => (0 : E) := by
      filter_upwards [hopen.mem_nhds hr'] with y hy using hzero y hy
    exact continuousAt_const.congr hev.symm

lemma hasDerivAt_norm_sq_complex {R : ℝ → ℂ} {r : ℝ} (hd : DifferentiableAt ℝ R r) :
    HasDerivAt (fun x => ‖R x‖ ^ 2) (2 * (starRingEnd ℂ (R r) * deriv R r).re) r := by
  have h1 : HasDerivAt (fun x => (R x).re) (deriv R r).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt
  have h2 : HasDerivAt (fun x => (R x).im) (deriv R r).im r :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt
  have hsq : (fun x => ‖R x‖ ^ 2) = fun x => (R x).re ^ 2 + (R x).im ^ 2 := by
    ext x
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd_sum := (h1.pow 2).add (h2.pow 2)
  convert hd_sum using 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma continuousOn_inv_Ioo : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Ioo (0 : ℝ) 1) :=
  continuousOn_id.inv₀ (fun _ hr => ne_of_gt hr.1)

/-- Equation `(1.3)`: `‖u‖_{H_k}² = |k|⁻² ‖R‖_{V_k}²` for `R ∈ C^∞_c(0, 1)`. -/
theorem modalHkSq_eq_radVkSq {k : ℝ} (hk : k ≠ 0) {R : ℝ → ℂ} (hR : IsRadialCore R) :
    modalHkSq R (modalZ k R) = |k|⁻¹ ^ 2 * radVkSq k R := by
  obtain ⟨δ, hδ0, _, hsub⟩ := exists_margin_of_tsupport_subset_Ioo hR.2.1 hR.2.2
  have hR_cont : Continuous R := hR.1.continuous
  have hR'_cont : Continuous (deriv R) := hR.1.continuous_deriv (by simp)
  have hcross_int : ∫ r in Set.Ioo (0 : ℝ) 1, 2 * (starRingEnd ℂ (R r) * deriv R r).re = 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y => ‖R y‖ ^ 2) (2 * (starRingEnd ℂ (R x) * deriv R x).re) x := by
      intro x _
      exact hasDerivAt_norm_sq_complex (hR.1.differentiable (by simp) x)
    have hint : IntervalIntegrable (fun x => 2 * (starRingEnd ℂ (R x) * deriv R x).re) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      have hconj : Continuous (fun x => starRingEnd ℂ (R x)) := Complex.conjCLE.continuous.comp hR_cont
      exact continuous_const.mul (Complex.continuous_re.comp (hconj.mul hR'_cont))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h0 : R 0 = 0 := eq_zero_of_not_mem_tsupport (fun h => by linarith [(hsub h).1])
    have h1 : R 1 = 0 := eq_zero_of_not_mem_tsupport (fun h => by linarith [(hsub h).2])
    simp [h0, h1]
  have hpt : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖modalZ k R r‖ ^ 2 * r =
        |k|⁻¹ ^ 2 * (‖deriv R r‖ ^ 2 * r + 2 * (starRingEnd ℂ (R r) * deriv R r).re +
          r⁻¹ ^ 2 * ‖R r‖ ^ 2 * r) := by
    intro r hr
    have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr.1
    unfold modalZ
    rw [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, div_pow, div_eq_mul_inv, mul_comm _ (|k| ^ 2)⁻¹, ← inv_pow, mul_assoc]
    congr 1
    have hnorm_add : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (starRingEnd ℂ b * a).re + ‖b‖ ^ 2 := by
      intro a b
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hnorm_add (deriv R r) (R r / (r : ℂ))]
    have hdiv : ‖R r / (r : ℂ)‖ ^ 2 = r⁻¹ ^ 2 * ‖R r‖ ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, div_pow, div_eq_mul_inv,
        mul_comm, inv_pow]
    have hre : (starRingEnd ℂ (R r / (r : ℂ)) * deriv R r).re * r =
        (starRingEnd ℂ (R r) * deriv R r).re := by
      rw [map_div₀, Complex.conj_ofReal, div_eq_mul_inv, ← Complex.ofReal_inv,
        mul_comm _ ((r⁻¹ : ℝ) : ℂ), mul_assoc, Complex.re_ofReal_mul]
      field_simp [hr0]
    rw [hdiv]
    have h1 : (‖deriv R r‖ ^ 2 + 2 * (starRingEnd ℂ (R r / (r : ℂ)) * deriv R r).re +
        r⁻¹ ^ 2 * ‖R r‖ ^ 2) * r =
        ‖deriv R r‖ ^ 2 * r + 2 * ((starRingEnd ℂ (R r / (r : ℂ)) * deriv R r).re * r) +
        r⁻¹ ^ 2 * ‖R r‖ ^ 2 * r := by ring
    rw [h1, hre]
  have hint1 : IntegrableOn (fun r => ‖deriv R r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) :=
    ((hR'_cont.norm.pow 2).mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun r => 2 * (starRingEnd ℂ (R r) * deriv R r).re) (Set.Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun r => 2 * (starRingEnd ℂ (R r) * deriv R r).re) :=
      continuous_const.mul (Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp hR_cont).mul hR'_cont))
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint3 : IntegrableOn (fun r => r⁻¹ ^ 2 * ‖R r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun r => r⁻¹ ^ 2 * ‖R r‖ ^ 2 * r) := by
      refine continuous_of_continuousOn_Ioo_of_margin hδ0 ?_ ?_
      · exact ((continuousOn_inv_Ioo.pow 2).mul (hR_cont.norm.pow 2).continuousOn).mul continuousOn_id
      · intro r hr
        have : R r = 0 := eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))
        simp [this]
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hintR : IntegrableOn (fun r => ‖R r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) :=
    ((hR_cont.norm.pow 2).mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hZ : radL2Sq (modalZ k R) =
      |k|⁻¹ ^ 2 * ((∫ r in Set.Ioo (0 : ℝ) 1, ‖deriv R r‖ ^ 2 * r) +
        ∫ r in Set.Ioo (0 : ℝ) 1, r⁻¹ ^ 2 * ‖R r‖ ^ 2 * r) := by
    unfold radL2Sq
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul]
    have hint12 : IntegrableOn
        (fun r => ‖deriv R r‖ ^ 2 * r + 2 * (starRingEnd ℂ (R r) * deriv R r).re)
        (Set.Ioo (0 : ℝ) 1) := hint1.add hint2
    rw [integral_add hint12 hint3, integral_add hint1 hint2, hcross_int, add_zero]
  have hVk : radVkSq k R =
      (∫ r in Set.Ioo (0 : ℝ) 1, ‖deriv R r‖ ^ 2 * r) +
        (∫ r in Set.Ioo (0 : ℝ) 1, r⁻¹ ^ 2 * ‖R r‖ ^ 2 * r) +
        k ^ 2 * ∫ r in Set.Ioo (0 : ℝ) 1, ‖R r‖ ^ 2 * r := by
    unfold radVkSq
    have hsplit : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (‖deriv R r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖R r‖ ^ 2) * r =
          (‖deriv R r‖ ^ 2 * r + r⁻¹ ^ 2 * ‖R r‖ ^ 2 * r) + k ^ 2 * (‖R r‖ ^ 2 * r) := by
      intro r _; ring
    have hint13 : IntegrableOn (fun r => ‖deriv R r‖ ^ 2 * r + r⁻¹ ^ 2 * ‖R r‖ ^ 2 * r)
        (Set.Ioo (0 : ℝ) 1) := hint1.add hint3
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit,
      integral_add hint13 (hintR.const_mul (k ^ 2)),
      integral_add hint1 hint3, integral_const_mul]
  unfold modalHkSq
  rw [hZ, hVk]
  unfold radL2Sq
  have hk_sq : |k|⁻¹ ^ 2 * k ^ 2 = 1 := by
    rw [inv_pow, sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 hk)]
  linear_combination -(∫ r in Set.Ioo (0 : ℝ) 1, ‖R r‖ ^ 2 * r) * hk_sq

/-- Square-root form of `(1.3)`: `‖u‖_{H_k} = |k|⁻¹ ‖R‖_{V_k}` for `R ∈ C^∞_c(0, 1)`. -/
theorem modalHk_eq_radVk {k : ℝ} (hk : k ≠ 0) {R : ℝ → ℂ} (hR : IsRadialCore R) :
    modalHk R (modalZ k R) = |k|⁻¹ * radVk k R := by
  unfold modalHk radVk
  rw [modalHkSq_eq_radVkSq hk hR, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Integration by parts for `[R, D_k f]` against the bilinear `V_k` form. -/
theorem radPair_radDk_eq_neg_form {k : ℝ} {R f : ℝ → ℂ}
    (hR : IsRadialCore R) (hf : ContDiffOn ℝ ∞ f (Set.Ioo (0 : ℝ) 1)) :
    radPair R (radDk k f) =
      -(∫ r in Set.Ioo (0 : ℝ) 1,
        (deriv R r * deriv f r + (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r) * (r : ℂ)) := by
  obtain ⟨δ, hδ0, _, hsub⟩ := exists_margin_of_tsupport_subset_Ioo hR.2.1 hR.2.2
  have hf1 : ContDiffOn ℝ ∞ (deriv f) (Set.Ioo (0 : ℝ) 1) :=
    hf.deriv_of_isOpen isOpen_Ioo (by simp)
  have hf2 : ContDiffOn ℝ ∞ (deriv (deriv f)) (Set.Ioo (0 : ℝ) 1) :=
    hf1.deriv_of_isOpen isOpen_Ioo (by simp)
  let g : ℝ → ℂ := fun r => if r ∈ Set.Ioo (0 : ℝ) 1 then (r : ℂ) * R r * deriv f r else 0
  let dg : ℝ → ℂ := fun r =>
    if r ∈ Set.Ioo (0 : ℝ) 1 then
      R r * (deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r) * (r : ℂ) +
        deriv R r * deriv f r * (r : ℂ)
    else 0
  have hg_zero : ∀ r, r ∉ Set.Icc δ (1 - δ) → g r = 0 := by
    intro r hr
    simp only [g]
    split_ifs
    · simp [eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))]
    · rfl
  have hdg_zero : ∀ r, r ∉ Set.Icc δ (1 - δ) → dg r = 0 := by
    intro r hr
    simp only [dg]
    split_ifs
    · have h1 : R r = 0 := eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))
      have h2 : deriv R r = 0 := deriv_eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))
      simp [h1, h2]
    · rfl
  have hdg_cont : Continuous dg := by
    refine continuous_of_continuousOn_Ioo_of_margin hδ0 ?_ hdg_zero
    refine ContinuousOn.congr ?_ (fun r hr => ite_eq_left hr)
    exact ((hR.1.continuous.continuousOn.mul
      (hf2.continuousOn.add ((Complex.continuous_ofReal.comp_continuousOn
        continuousOn_inv_Ioo).mul hf1.continuousOn))).mul
      Complex.continuous_ofReal.continuousOn).add
      (((hR.1.continuous_deriv (by simp)).continuousOn.mul hf1.continuousOn).mul
        Complex.continuous_ofReal.continuousOn)
  have hg_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (dg r) r := by
    intro r _
    by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
    · have hopen := isOpen_Ioo.mem_nhds hr
      have hev : g =ᶠ[𝓝 r] fun y => (y : ℂ) * R y * deriv f y := by
        filter_upwards [hopen] with y hy using ite_eq_left hy
      have hd1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      have hdR : HasDerivAt R (deriv R r) r := (hR.1.differentiable (by simp) r).hasDerivAt
      have hdf' : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
        ((hf1.contDiffAt hopen).differentiableAt (by simp)).hasDerivAt
      have hprod := (hd1.mul hdR).mul hdf'
      refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [dg, ite_eq_left hr]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr.1)
      have hinv : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
        rw [Complex.ofReal_inv, inv_mul_cancel₀ hr0]
      calc (1 * R r + (r : ℂ) * deriv R r) * deriv f r + (r : ℂ) * R r * deriv (deriv f) r
          = R r * (deriv (deriv f) r * (r : ℂ)) + R r * (1 * deriv f r) +
              deriv R r * deriv f r * (r : ℂ) := by ring
        _ = R r * (deriv (deriv f) r * (r : ℂ)) + R r * ((((r⁻¹ : ℝ) : ℂ) * (r : ℂ)) * deriv f r) +
              deriv R r * deriv f r * (r : ℂ) := by rw [hinv]
        _ = R r * (deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r) * (r : ℂ) +
              deriv R r * deriv f r * (r : ℂ) := by ring
    · have hopen : IsOpen (Set.Icc δ (1 - δ))ᶜ := isClosed_Icc.isOpen_compl
      have hr' : r ∈ (Set.Icc δ (1 - δ))ᶜ := fun hmem =>
        hr ⟨lt_of_lt_of_le hδ0 hmem.1, lt_of_le_of_lt hmem.2 (by linarith)⟩
      have hev : g =ᶠ[𝓝 r] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hr'] with y hy using hg_zero y hy
      rw [hdg_zero r hr']
      exact (hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hev
  have hftc : ∫ r in Set.Ioo (0 : ℝ) 1, dg r = 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hdg_cont.intervalIntegrable 0 1)]
    have h0 : g 0 = 0 := hg_zero 0 (fun h => by linarith [h.1])
    have h1 : g 1 = 0 := hg_zero 1 (fun h => by linarith [h.2])
    simp [h0, h1]
  have hint_a : IntegrableOn
      (fun r => R r * (deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r) * (r : ℂ))
      (Set.Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun r => if r ∈ Set.Ioo (0 : ℝ) 1 then
        R r * (deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r) * (r : ℂ) else 0) := by
      refine continuous_of_continuousOn_Ioo_of_margin hδ0 ?_ ?_
      · refine ContinuousOn.congr ?_ (fun r hr => ite_eq_left hr)
        exact (hR.1.continuous.continuousOn.mul (hf2.continuousOn.add
          ((Complex.continuous_ofReal.comp_continuousOn continuousOn_inv_Ioo).mul
            hf1.continuousOn))).mul Complex.continuous_ofReal.continuousOn
      · intro r hr
        by_cases hmem : r ∈ Set.Ioo (0 : ℝ) 1 <;>
          simp [hmem, eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))]
    exact (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun r hr => ite_eq_left hr) measurableSet_Ioo
  have hint_b : IntegrableOn (fun r => deriv R r * deriv f r * (r : ℂ)) (Set.Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun r => if r ∈ Set.Ioo (0 : ℝ) 1 then
        deriv R r * deriv f r * (r : ℂ) else 0) := by
      refine continuous_of_continuousOn_Ioo_of_margin hδ0 ?_ ?_
      · refine ContinuousOn.congr ?_ (fun r hr => ite_eq_left hr)
        exact ((hR.1.continuous_deriv (by simp)).continuousOn.mul hf1.continuousOn).mul
          Complex.continuous_ofReal.continuousOn
      · intro r hr
        by_cases hmem : r ∈ Set.Ioo (0 : ℝ) 1 <;>
          simp [hmem, deriv_eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))]
    exact (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun r hr => ite_eq_left hr) measurableSet_Ioo
  have hint_c : IntegrableOn
      (fun r => (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r * (r : ℂ)) (Set.Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun r => if r ∈ Set.Ioo (0 : ℝ) 1 then
        (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r * (r : ℂ) else 0) := by
      refine continuous_of_continuousOn_Ioo_of_margin hδ0 ?_ ?_
      · refine ContinuousOn.congr ?_ (fun r hr => ite_eq_left hr)
        exact (((Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_inv_Ioo.pow 2).add continuousOn_const)).mul
          hR.1.continuous.continuousOn).mul hf.continuousOn).mul Complex.continuous_ofReal.continuousOn
      · intro r hr
        by_cases hmem : r ∈ Set.Ioo (0 : ℝ) 1 <;>
          simp [hmem, eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))]
    exact (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun r hr => ite_eq_left hr) measurableSet_Ioo
  have hibp : (∫ r in Set.Ioo (0 : ℝ) 1,
        R r * (deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r) * (r : ℂ)) =
      -(∫ r in Set.Ioo (0 : ℝ) 1, deriv R r * deriv f r * (r : ℂ)) := by
    have hsum : (∫ r in Set.Ioo (0 : ℝ) 1,
          (R r * (deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r) * (r : ℂ) +
            deriv R r * deriv f r * (r : ℂ))) = 0 := by
      rw [← hftc]
      exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => (ite_eq_left hr).symm)
    rw [integral_add hint_a hint_b] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  unfold radPair radDk
  have h1 : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      R r * (deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r -
        (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * f r) * (r : ℂ) =
      R r * (deriv (deriv f) r + ((r⁻¹ : ℝ) : ℂ) * deriv f r) * (r : ℂ) -
        (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r * (r : ℂ) := by
    intro r _; ring
  have h2 : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (deriv R r * deriv f r + (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r) * (r : ℂ) =
      deriv R r * deriv f r * (r : ℂ) +
        (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r * (r : ℂ) := by
    intro r _; ring
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_sub hint_a hint_c, hibp,
    setIntegral_congr_fun measurableSet_Ioo h2, integral_add hint_b hint_c]
  ring

/-- Bilinear symmetry `[R, D_k f] = [D_k R, f]` for `R, f ∈ C^∞_c(0, 1)`. -/
theorem radPair_radDk_symm {k : ℝ} {R f : ℝ → ℂ} (hR : IsRadialCore R) (hf : IsRadialCore f) :
    radPair R (radDk k f) = radPair (radDk k R) f := by
  have h1 := radPair_radDk_eq_neg_form (k := k) hR hf.1.contDiffOn
  have h2 := radPair_radDk_eq_neg_form (k := k) hf hR.1.contDiffOn
  have hcomm : radPair (radDk k R) f = radPair f (radDk k R) := by
    unfold radPair
    refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => by ring)
  rw [hcomm, h1, h2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => by ring)

lemma radVkSq_integrable_of_isRadialCore (k : ℝ) {f : ℝ → ℂ} (hf : IsRadialCore f) :
    IntegrableOn (fun r => (‖deriv f r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) * r)
      (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨δ, hδ0, _, hsub⟩ := exists_margin_of_tsupport_subset_Ioo hf.2.1 hf.2.2
  have hc : Continuous (fun r => (‖deriv f r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) * r) := by
    refine continuous_of_continuousOn_Ioo_of_margin hδ0 ?_ ?_
    · exact ((((hf.1.continuous_deriv (by simp)).norm.pow 2).continuousOn).add
        (((continuousOn_inv_Ioo.pow 2).add continuousOn_const).mul
          (hf.1.continuous.norm.pow 2).continuousOn)).mul continuousOn_id
    · intro r hr
      have h1 : f r = 0 := eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))
      have h2 : deriv f r = 0 := deriv_eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))
      simp [h1, h2]
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma radVkSq_nonneg (k : ℝ) (f : ℝ → ℂ) : 0 ≤ radVkSq k f := by
  unfold radVkSq
  refine setIntegral_nonneg measurableSet_Ioo (fun r hr => ?_)
  have hr0 : 0 ≤ r := le_of_lt hr.1
  positivity

/-- Cauchy--Schwarz bound `|[R, D_k f]| ≤ |k| ‖u‖_{H_k} ‖f‖_{V_k}`. -/
theorem radPair_radDk_le {k : ℝ} (hk : k ≠ 0) {R f : ℝ → ℂ}
    (hR : IsRadialCore R) (hf : IsRadialCore f) :
    ‖radPair R (radDk k f)‖ ≤ |k| * modalHk R (modalZ k R) * radVk k f := by
  rw [modalHk_eq_radVk hk hR, mul_inv_cancel_left₀ (abs_ne_zero.mpr hk)]
  rw [radPair_radDk_eq_neg_form hR hf.1.contDiffOn, norm_neg]
  let A : ℝ := radVkSq k R
  let B : ℝ := radVkSq k f
  let Cfun : ℝ → ℝ := fun r =>
    (‖deriv R r‖ * ‖deriv f r‖ + (r⁻¹ ^ 2 + k ^ 2) * ‖R r‖ * ‖f r‖) * r
  let C : ℝ := ∫ r in Set.Ioo (0 : ℝ) 1, Cfun r
  have hintR := radVkSq_integrable_of_isRadialCore k hR
  have hintf := radVkSq_integrable_of_isRadialCore k hf
  have hintC : IntegrableOn Cfun (Set.Ioo (0 : ℝ) 1) := by
    obtain ⟨δ, hδ0, _, hsub⟩ := exists_margin_of_tsupport_subset_Ioo hR.2.1 hR.2.2
    have hc : Continuous Cfun := by
      refine continuous_of_continuousOn_Ioo_of_margin hδ0 ?_ ?_
      · exact ((((hR.1.continuous_deriv (by simp)).norm.mul
          (hf.1.continuous_deriv (by simp)).norm).continuousOn).add
          ((((continuousOn_inv_Ioo.pow 2).add continuousOn_const).mul
            hR.1.continuous.norm.continuousOn).mul hf.1.continuous.norm.continuousOn)).mul
          continuousOn_id
      · intro r hr
        simp [Cfun, eq_zero_of_not_mem_tsupport (fun h => hr (hsub h)),
          deriv_eq_zero_of_not_mem_tsupport (fun h => hr (hsub h))]
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnorm_le : ‖∫ r in Set.Ioo (0 : ℝ) 1,
      (deriv R r * deriv f r + (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r) * (r : ℂ)‖ ≤ C := by
    have hpt_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ‖(deriv R r * deriv f r + (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r) * (r : ℂ)‖ ≤ Cfun r := by
      intro r hr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := norm_add_le (deriv R r * deriv f r)
        ((((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ 2 + k ^ 2)] at h1
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hr.1)
    have hnorm_int : IntegrableOn
        (fun r => ‖(deriv R r * deriv f r + (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r) * (r : ℂ)‖)
        (Set.Ioo (0 : ℝ) 1) := by
      refine hintC.mono' ?_ ?_
      · exact (((((hR.1.continuous_deriv (by simp)).mul (hf.1.continuous_deriv (by simp))).continuousOn.add
          (((Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_inv_Ioo.pow 2).add continuousOn_const)).mul
            hR.1.continuous.continuousOn).mul hf.1.continuous.continuousOn)).mul
          Complex.continuous_ofReal.continuousOn).norm).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt_le r hr
    calc ‖∫ r in Set.Ioo (0 : ℝ) 1,
          (deriv R r * deriv f r + (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r) * (r : ℂ)‖
        ≤ ∫ r in Set.Ioo (0 : ℝ) 1,
          ‖(deriv R r * deriv f r + (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * R r * f r) * (r : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ C := setIntegral_mono_on hnorm_int hintC measurableSet_Ioo hpt_le
  have hC_nonneg : 0 ≤ C := by
    refine setIntegral_nonneg measurableSet_Ioo (fun r hr => ?_)
    have hr0 : 0 ≤ r := le_of_lt hr.1
    dsimp only [Cfun]
    positivity
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := by
    intro t
    have hsum : t ^ 2 * A + 2 * t * C + B =
        ∫ r in Set.Ioo (0 : ℝ) 1,
          (t ^ 2 * ((‖deriv R r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖R r‖ ^ 2) * r) +
            2 * t * Cfun r +
            ((‖deriv f r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) * r)) := by
      dsimp only [A, B, C, radVkSq]
      have h12 : IntegrableOn
          (fun r => t ^ 2 * ((‖deriv R r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖R r‖ ^ 2) * r) + 2 * t * Cfun r)
          (Set.Ioo (0 : ℝ) 1) := (hintR.const_mul (t ^ 2)).add (hintC.const_mul (2 * t))
      rw [integral_add h12 hintf, integral_add (hintR.const_mul (t ^ 2)) (hintC.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [hsum]
    refine setIntegral_nonneg measurableSet_Ioo (fun r hr => ?_)
    have hr0 : 0 ≤ r := le_of_lt hr.1
    have hcoeff : 0 ≤ r⁻¹ ^ 2 + k ^ 2 := by positivity
    have hid : t ^ 2 * ((‖deriv R r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖R r‖ ^ 2) * r) +
        2 * t * Cfun r +
        ((‖deriv f r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) * r) =
        ((t * ‖deriv R r‖ + ‖deriv f r‖) ^ 2 +
          (r⁻¹ ^ 2 + k ^ 2) * (t * ‖R r‖ + ‖f r‖) ^ 2) * r := by
      dsimp only [Cfun]; ring
    rw [hid]
    positivity
  have hCS : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · have h0 : C = 0 := by
        by_contra hne
        have hlt := hquad (-(B + 1) / (2 * C))
        rw [hA, mul_zero, zero_add] at hlt
        have : 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by field_simp [hne]; ring
        linarith
      rw [h0, hA]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne (radVkSq_nonneg k R) (Ne.symm hA)
      have hmin := hquad (-C / A)
      have : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hA]; ring
      rw [this, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hC_le : C ≤ radVk k R * radVk k f := by
    unfold radVk
    rw [← Real.sqrt_mul (radVkSq_nonneg k R)]
    exact (Real.le_sqrt hC_nonneg (mul_nonneg (radVkSq_nonneg k R) (radVkSq_nonneg k f))).mpr hCS
  exact hnorm_le.trans hC_le

/-- Exact dual norm: `sup_{R₀ ∈ C^∞_c(0,1), u₀ ≠ 0} |[R₀, D_k f]| / ‖u₀‖_{H_k} = |k| ‖f‖_{V_k}`. -/
theorem radPair_radDk_dual_norm {k : ℝ} (hk : k ≠ 0) {f : ℝ → ℂ} (hf : IsRadialCore f) :
    sSup {x : ℝ | ∃ R₀ : ℝ → ℂ, IsRadialCore R₀ ∧
      modalHk R₀ (modalZ k R₀) ≠ 0 ∧
      x = ‖radPair R₀ (radDk k f)‖ / modalHk R₀ (modalZ k R₀)} = |k| * radVk k f := by
  set S : Set ℝ := {x : ℝ | ∃ R₀ : ℝ → ℂ, IsRadialCore R₀ ∧
    modalHk R₀ (modalZ k R₀) ≠ 0 ∧
    x = ‖radPair R₀ (radDk k f)‖ / modalHk R₀ (modalZ k R₀)}
  have hcore_pos : 0 < radL2Sq coreBumpC := by
    unfold radL2Sq
    have hcont : Continuous (fun r => ‖coreBumpC r‖ ^ 2 * r) :=
      (coreBumpC_isRadialCore.1.continuous.norm.pow 2).mul continuous_id
    have hnonneg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ‖coreBumpC r‖ ^ 2 * r := fun r hr =>
      mul_nonneg (sq_nonneg _) (le_of_lt hr.1)
    have hpos : 0 < ‖coreBumpC (1 / 2)‖ ^ 2 * (1 / 2 : ℝ) := by
      have hb := coreBump_pos_half
      have hnorm : ‖coreBumpC (1 / 2)‖ = coreBump (1 / 2) := by
        unfold coreBumpC
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
      rw [hnorm]; positivity
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg)
      (hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
    have hopen : IsOpen ((fun r => ‖coreBumpC r‖ ^ 2 * r) ⁻¹' Set.Ioi 0 ∩ Set.Ioo 0 1) :=
      (isOpen_Ioi.preimage hcont).inter isOpen_Ioo
    have hmem : (1 / 2 : ℝ) ∈ (fun r => ‖coreBumpC r‖ ^ 2 * r) ⁻¹' Set.Ioi 0 ∩ Set.Ioo 0 1 :=
      ⟨hpos, by norm_num, by norm_num⟩
    have hsub : ((fun r => ‖coreBumpC r‖ ^ 2 * r) ⁻¹' Set.Ioi 0 ∩ Set.Ioo 0 1) ⊆
        Function.support (fun r => ‖coreBumpC r‖ ^ 2 * r) ∩ Set.Ioo 0 1 :=
      fun r hr => ⟨ne_of_gt hr.1, hr.2⟩
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨1 / 2, hmem⟩) (measure_mono hsub)
  have hcore_ne : modalHk coreBumpC (modalZ k coreBumpC) ≠ 0 := by
    unfold modalHk modalHkSq
    have hZ0 : 0 ≤ radL2Sq (modalZ k coreBumpC) :=
      setIntegral_nonneg measurableSet_Ioo (fun r hr => mul_nonneg (sq_nonneg _) (le_of_lt hr.1))
    exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hS_ne : S.Nonempty := ⟨_, coreBumpC, coreBumpC_isRadialCore, hcore_ne, rfl⟩
  have hupper : ∀ x ∈ S, x ≤ |k| * radVk k f := by
    rintro x ⟨R₀, hR₀, hne, rfl⟩
    have hpos : 0 < modalHk R₀ (modalZ k R₀) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
    rw [div_le_iff₀ hpos]
    calc ‖radPair R₀ (radDk k f)‖ ≤ |k| * modalHk R₀ (modalZ k R₀) * radVk k f :=
          radPair_radDk_le hk hR₀ hf
      _ = |k| * radVk k f * modalHk R₀ (modalZ k R₀) := by ring
  refine le_antisymm (csSup_le hS_ne hupper) ?_
  by_cases hf0 : radVk k f = 0
  · rw [hf0, mul_zero]
    rcases hS_ne with ⟨x, hx⟩
    have hx0 : 0 ≤ x := by
      rcases hx with ⟨R₀, _, _, rfl⟩
      exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    exact hx0.trans (le_csSup ⟨|k| * radVk k f, hupper⟩ hx)
  · have hfpos : 0 < radVk k f := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hf0)
    let R₀ : ℝ → ℂ := fun r => starRingEnd ℂ (f r)
    have hR₀ : IsRadialCore R₀ := by
      refine ⟨Complex.conjCLE.contDiff.comp hf.1,
        hf.2.1.comp_left (map_zero (starRingEnd ℂ)), ?_⟩
      exact (tsupport_comp_subset (map_zero (starRingEnd ℂ)) _).trans hf.2.2
    have hR₀_deriv : ∀ r, deriv R₀ r = starRingEnd ℂ (deriv f r) := by
      intro r
      have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r
        (hf.1.differentiable (by simp) r).hasDerivAt
      exact h.deriv
    have hR₀_vk : radVkSq k R₀ = radVkSq k f := by
      unfold radVkSq
      refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => ?_)
      simp [R₀, hR₀_deriv]
    have hR₀_hk : modalHk R₀ (modalZ k R₀) = |k|⁻¹ * radVk k f := by
      rw [modalHk_eq_radVk hk hR₀, radVk, hR₀_vk]; rfl
    have hR₀_ne : modalHk R₀ (modalZ k R₀) ≠ 0 := by
      rw [hR₀_hk]; exact mul_ne_zero (inv_ne_zero (abs_ne_zero.mpr hk)) hf0
    have hpair : radPair R₀ (radDk k f) = -((radVkSq k f : ℝ) : ℂ) := by
      rw [radPair_radDk_eq_neg_form hR₀ hf.1.contDiffOn]
      congr 1
      unfold radVkSq
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
        (radVkSq_integrable_of_isRadialCore k hf)]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => ?_)
      simp only [R₀, hR₀_deriv, Complex.ofRealCLM_apply, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_pow]
      have h1 : (starRingEnd ℂ) (deriv f r) * deriv f r = ((‖deriv f r‖ : ℂ) ^ 2) := by
        simpa [Complex.ofReal_pow] using Complex.conj_mul' (deriv f r)
      have h2 : (starRingEnd ℂ) (f r) * f r = ((‖f r‖ : ℂ) ^ 2) := by
        simpa [Complex.ofReal_pow] using Complex.conj_mul' (f r)
      linear_combination (r : ℂ) * h1 + (((r⁻¹ : ℝ) : ℂ) ^ 2 + (k : ℂ) ^ 2) * (r : ℂ) * h2
    have hval : ‖radPair R₀ (radDk k f)‖ / modalHk R₀ (modalZ k R₀) = |k| * radVk k f := by
      rw [hpair, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radVkSq_nonneg k f),
        hR₀_hk]
      have hsq : radVkSq k f = radVk k f ^ 2 := (Real.sq_sqrt (radVkSq_nonneg k f)).symm
      rw [hsq]
      have hkpos : |k| ≠ 0 := abs_ne_zero.mpr hk
      field_simp [hf0, hkpos]
    have hmem : |k| * radVk k f ∈ S := ⟨R₀, hR₀, hR₀_ne, hval.symm⟩
    exact le_csSup ⟨|k| * radVk k f, hupper⟩ hmem

/-- Existence of a smooth compactly supported cutoff `ζ ∈ C^∞_c(0, 1)` equal to `1` near `supp ψ`. -/
theorem exists_cutoff {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) :
    ∃ ζ : ℝ → ℝ, IsRealRadialCore ζ ∧
      ∃ U : Set ℝ, IsOpen U ∧ tsupport ψ ⊆ U ∧ ∀ r ∈ U, ζ r = 1 := by
  obtain ⟨δ, hδ0, _, hsub⟩ := exists_margin_of_tsupport_subset_Ioo hψ.2.1 hψ.2.2
  let ε : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  let ζ : ℝ → ℝ := fun r =>
    Real.smoothTransition ((r - (δ - 2 * ε)) / ε) *
      Real.smoothTransition (((1 - δ + 2 * ε) - r) / ε)
  have hζ_cont : ContDiff ℝ ∞ ζ := by
    have h1 : ContDiff ℝ ∞ (fun r : ℝ => (r - (δ - 2 * ε)) / ε) :=
      (contDiff_id.sub contDiff_const).div_const ε
    have h2 : ContDiff ℝ ∞ (fun r : ℝ => ((1 - δ + 2 * ε) - r) / ε) :=
      (contDiff_const.sub contDiff_id).div_const ε
    exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)
  have hζ_supp : tsupport ζ ⊆ Set.Icc (δ - 2 * ε) (1 - δ + 2 * ε) := by
    refine closure_minimal ?_ isClosed_Icc
    intro r hr
    rw [Function.mem_support] at hr
    constructor
    · by_contra hlt
      push Not at hlt
      have hle : (r - (δ - 2 * ε)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε)
      simp [ζ, Real.smoothTransition.zero_of_nonpos hle] at hr
    · by_contra hgt
      push Not at hgt
      have hle : ((1 - δ + 2 * ε) - r) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε)
      simp [ζ, Real.smoothTransition.zero_of_nonpos hle] at hr
  have hζ_core : IsRealRadialCore ζ := by
    refine ⟨hζ_cont, isCompact_Icc.of_isClosed_subset (isClosed_tsupport ζ) hζ_supp, ?_⟩
    intro r hr
    have h := hζ_supp hr
    dsimp only [ε] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨ζ, hζ_core, Set.Ioo (δ - ε) (1 - δ + ε), isOpen_Ioo, ?_, ?_⟩
  · intro r hr
    have h := hsub hr
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro r hr
    have h1 : 1 ≤ (r - (δ - 2 * ε)) / ε := by
      rw [one_le_div hε]; linarith [hr.1]
    have h2 : 1 ≤ ((1 - δ + 2 * ε) - r) / ε := by
      rw [one_le_div hε]; linarith [hr.2]
    simp [ζ, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]

/-- Existence of a smooth 1-Lipschitz distance function `d` vanishing on `supp ψ`
and bounded below by `d₀ > 0` on `supp ζ'`. -/
theorem exists_smooth_distance {ψ : ℝ → ℂ} {ζ : ℝ → ℝ}
    (hψ : IsRadialCore ψ) (hζ : IsRealRadialCore ζ)
    (hζ_one : ∃ U : Set ℝ, IsOpen U ∧ tsupport ψ ⊆ U ∧ ∀ r ∈ U, ζ r = 1) :
    ∃ (d : ℝ → ℝ) (d₀ : ℝ),
      0 < d₀ ∧ ContDiff ℝ ∞ d ∧ (∀ r, 0 ≤ d r) ∧
      (∀ r ∈ tsupport ψ, d r = 0) ∧
      (∀ r, |deriv d r| ≤ 1) ∧
      (∀ r ∈ tsupport (deriv ζ), d₀ ≤ d r) ∧
      (∃ M, ∀ r ∈ Set.Ioo (0 : ℝ) 1, d r ≤ M) := by
  let K₁ : Set ℝ := tsupport ψ
  let K₂ : Set ℝ := tsupport (deriv ζ)
  by_cases hK₁ : K₁ = ∅
  · refine ⟨fun _ => 1, 1, zero_lt_one, contDiff_const, fun _ => zero_le_one,
      fun r hr => by change r ∈ K₁ at hr; rw [hK₁] at hr; exact False.elim hr,
      fun r => by simp, fun _ _ => le_rfl, ⟨1, fun _ _ => le_rfl⟩⟩
  · by_cases hK₂ : K₂ = ∅
    · refine ⟨fun _ => 0, 1, zero_lt_one, contDiff_const, fun _ => le_rfl,
        fun _ _ => rfl, fun r => by simp,
        fun r hr => by change r ∈ K₂ at hr; rw [hK₂] at hr; exact False.elim hr, ⟨0, fun _ _ => le_rfl⟩⟩
    · have hK₁_ne : K₁.Nonempty := Set.ne_empty_iff_nonempty.mp hK₁
      have hK₂_ne : K₂.Nonempty := Set.ne_empty_iff_nonempty.mp hK₂
      have hK₁_cp : IsCompact K₁ := hψ.2.1.isCompact
      have hK₂_cp : IsCompact K₂ := hζ.2.1.deriv.isCompact
      rcases hζ_one with ⟨U, hU_open, hU_sub, hU_one⟩
      have hdisj : Disjoint K₁ K₂ := by
        rw [Set.disjoint_left]
        intro r hr1 hr2
        have hderiv0 : ∀ y ∈ U, deriv ζ y = 0 := by
          intro y hy
          have hev : ζ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [hU_open.mem_nhds hy] with z hz using hU_one z hz
          rw [hev.deriv_eq, deriv_const]
        have hsub_compl : Function.support (deriv ζ) ⊆ Uᶜ := by
          intro y hy hyU
          exact hy (hderiv0 y hyU)
        have hcl : K₂ ⊆ Uᶜ := closure_minimal hsub_compl hU_open.isClosed_compl
        exact hcl hr2 (hU_sub hr1)
      have hdist_pos : ∀ x ∈ K₂, 0 < Metric.infDist x K₁ := by
        intro x hx
        rw [← (isClosed_tsupport ψ).notMem_iff_infDist_pos hK₁_ne]
        exact fun hx1 => Set.disjoint_left.mp hdisj hx1 hx
      obtain ⟨x₀, hx₀, hmin⟩ := hK₂_cp.exists_isMinOn hK₂_ne
        (Metric.continuous_infDist_pt K₁).continuousOn
      set D : ℝ := Metric.infDist x₀ K₁
      have hD : 0 < D := hdist_pos x₀ hx₀
      set δ : ℝ := D / 3
      have hδ : 0 < δ := by positivity
      let S : Set ℝ := {y : ℝ | Metric.infDist y K₁ ≤ δ}
      have hS_ne : S.Nonempty := by
        obtain ⟨y, hy⟩ := hK₁_ne
        exact ⟨y, by change Metric.infDist y K₁ ≤ δ; rw [Metric.infDist_zero_of_mem hy]; exact le_of_lt hδ⟩
      let g : ℝ → ℝ := fun x => Metric.infDist x S
      let bump : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
      let ρ : ℝ → ℝ := bump.normed volume
      have hρ_nonneg : ∀ u, 0 ≤ ρ u := bump.nonneg_normed
      have hρ_int : ∫ u : ℝ, ρ u = 1 := bump.integral_normed
      have hρ_cont : ContDiff ℝ ∞ ρ := bump.contDiff_normed
      have hρ_cs : HasCompactSupport ρ := bump.hasCompactSupport_normed
      have hρ_supp : ∀ u, δ ≤ |u| → ρ u = 0 := by
        intro u hu
        have h0 : (bump : ℝ → ℝ) u = 0 := by
          apply bump.zero_of_le_dist
          simpa [Real.dist_eq] using hu
        simp [ρ, ContDiffBump.normed_def, h0]
      let d : ℝ → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
      have hd_eq : ∀ x, d x = ∫ u : ℝ, ρ u * g (x - u) := by
        intro x
        simp [d, convolution_def]
      have hd_smooth : ContDiff ℝ ∞ d :=
        hρ_cs.contDiff_convolution_left _ hρ_cont (Metric.continuous_infDist_pt S).locallyIntegrable
      have hd_nonneg : ∀ x, 0 ≤ d x := fun x => by
        rw [hd_eq x]
        exact integral_nonneg (fun u => mul_nonneg (hρ_nonneg u) Metric.infDist_nonneg)
      have hd_zero_K₁ : ∀ x ∈ K₁, d x = 0 := by
        intro x hx
        rw [hd_eq x]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
        by_cases hu : |u| < δ
        · have hmem : x - u ∈ S := by
            change Metric.infDist (x - u) K₁ ≤ δ
            calc Metric.infDist (x - u) K₁ ≤ dist (x - u) x := Metric.infDist_le_dist_of_mem hx
              _ = |u| := by rw [Real.dist_eq]; simp [abs_neg]
              _ ≤ δ := le_of_lt hu
          simp [g, Metric.infDist_zero_of_mem hmem]
        · push Not at hu
          simp [hρ_supp u hu]
      have hd_ge_K₂ : ∀ x ∈ K₂, δ ≤ d x := by
        intro x hx
        rw [hd_eq x]
        have hge : ∀ u, δ * ρ u ≤ ρ u * g (x - u) := by
          intro u
          by_cases hu : |u| < δ
          · have hg_ge : δ ≤ g (x - u) := by
              have h1 : Metric.infDist x K₁ ≤ Metric.infDist (x - u) K₁ + dist x (x - u) :=
                Metric.infDist_le_infDist_add_dist
              have h2 : Metric.infDist (x - u) K₁ ≤ Metric.infDist (x - u) S + δ := by
                have hforall : ∀ y ∈ S, Metric.infDist (x - u) K₁ - δ ≤ dist (x - u) y := fun y hy => by
                  have := Metric.infDist_le_infDist_add_dist (x := x - u) (y := y) (s := K₁)
                  have hy' : Metric.infDist y K₁ ≤ δ := hy
                  linarith
                have hle : Metric.infDist (x - u) K₁ - δ ≤ Metric.infDist (x - u) S :=
                  (Metric.le_infDist hS_ne).mpr hforall
                linarith
              have hdx : D ≤ Metric.infDist x K₁ := hmin hx
              have hdu : dist x (x - u) = |u| := by rw [Real.dist_eq]; simp
              change δ ≤ Metric.infDist (x - u) S
              have hD3 : D = 3 * δ := by dsimp only [δ]; ring
              linarith
            nlinarith [hρ_nonneg u]
          · push Not at hu
            simp [hρ_supp u hu]
        have hint_ρ : Integrable (fun u => δ * ρ u) :=
          (hρ_cont.continuous.integrable_of_hasCompactSupport hρ_cs).const_mul δ
        have hint_d : Integrable (fun u => ρ u * g (x - u)) :=
          (hρ_cont.continuous.mul
            ((Metric.continuous_infDist_pt S).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            hρ_cs.mul_right
        calc δ = δ * 1 := (mul_one δ).symm
          _ = ∫ u, δ * ρ u := by rw [integral_const_mul, hρ_int]
          _ ≤ ∫ u, ρ u * g (x - u) := integral_mono hint_ρ hint_d hge
      have hd_lip : LipschitzWith 1 d := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, hd_eq x, hd_eq y]
        have hint_x : Integrable (fun u => ρ u * g (x - u)) :=
          (hρ_cont.continuous.mul
            ((Metric.continuous_infDist_pt S).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            hρ_cs.mul_right
        have hint_y : Integrable (fun u => ρ u * g (y - u)) :=
          (hρ_cont.continuous.mul
            ((Metric.continuous_infDist_pt S).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            hρ_cs.mul_right
        have hsub_int : (∫ u, ρ u * g (x - u)) - (∫ u, ρ u * g (y - u)) =
            ∫ u, ρ u * (g (x - u) - g (y - u)) := by
          rw [← integral_sub hint_x hint_y]
          congr 1; ext u; ring
        rw [hsub_int]
        have hbound : ∀ u, ‖ρ u * (g (x - u) - g (y - u))‖ ≤ |x - y| * ρ u := by
          intro u
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg u)]
          have hglip : |g (x - u) - g (y - u)| ≤ |x - y| := by
            have := Metric.lipschitz_infDist_pt S
            simpa [Real.dist_eq, sub_sub_sub_cancel_right] using this.dist_le_mul (x - u) (y - u)
          nlinarith [hρ_nonneg u]
        have hint_b : Integrable (fun u => |x - y| * ρ u) :=
          (hρ_cont.continuous.integrable_of_hasCompactSupport hρ_cs).const_mul _
        have hint_diff : Integrable (fun u => ‖ρ u * (g (x - u) - g (y - u))‖) :=
          ((hint_x.sub hint_y).congr (Eventually.of_forall fun u => (mul_sub (ρ u) _ _).symm)).norm
        calc |∫ u, ρ u * (g (x - u) - g (y - u))|
            = ‖∫ u, ρ u * (g (x - u) - g (y - u))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ u, ‖ρ u * (g (x - u) - g (y - u))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ u, |x - y| * ρ u := integral_mono hint_diff hint_b hbound
          _ = |x - y| := by rw [integral_const_mul, hρ_int, mul_one]
          _ = dist x y := (Real.dist_eq x y).symm
      have hd_deriv_le : ∀ r, |deriv d r| ≤ 1 := by
        intro r
        have hslope : Tendsto (fun t : ℝ => ‖t⁻¹ • (d (r + t) - d r)‖) (𝓝[≠] 0) (𝓝 ‖deriv d r‖) :=
          (hasDerivAt_iff_tendsto_slope_zero.mp (hd_smooth.differentiable (by simp) r).hasDerivAt).norm
        have hle1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (d (r + t) - d r)‖ ≤ 1 := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
          have hlip := hd_lip.dist_le_mul (r + t) r
          rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hlip
          rw [inv_mul_le_iff₀ (abs_pos.mpr ht), mul_one]
          exact hlip
        simpa [Real.norm_eq_abs] using le_of_tendsto hslope hle1
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hd_smooth.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
      refine ⟨d, δ, hδ, hd_smooth, hd_nonneg, hd_zero_K₁, hd_deriv_le, hd_ge_K₂,
        ⟨M, fun r hr => le_trans (le_abs_self _) (hM r (Ioo_subset_Icc_self hr))⟩⟩

/-- Multiplication by a smooth cutoff `ζ ∈ C^∞_c(0, 1)` is uniformly bounded on `V_k` for `k ∈ K`. -/
theorem radVk_mul_cutoff_le {ζ : ℝ → ℝ} (hζ : IsRealRadialCore ζ)
    {K : Set ℝ} (_hK : IsCompact K) (_hK0 : (0 : ℝ) ∉ K) :
    ∃ C > 0, ∀ k ∈ K, ∀ f : ℝ → ℂ,
      ContDiffOn ℝ ∞ f (Set.Ioo (0 : ℝ) 1) →
      IntegrableOn (fun r => (‖deriv f r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) * r)
        (Set.Ioo (0 : ℝ) 1) →
      radVk k (fun r => (ζ r : ℂ) * f r) ≤ C * radVk k f := by
  obtain ⟨M₀, hM₀⟩ := hζ.2.1.exists_bound_of_continuous hζ.1.continuous
  obtain ⟨M₁, hM₁⟩ := hζ.2.1.deriv.exists_bound_of_continuous (hζ.1.continuous_deriv (by simp))
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 0)
  set Csq : ℝ := 2 * M₀ ^ 2 + 2 * M₁ ^ 2 + M₀ ^ 2 + 1
  have hCsq_pos : 0 < Csq := by positivity
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq_pos, fun k _ f hf hint => ?_⟩
  unfold radVk
  rw [← Real.sqrt_mul (le_of_lt hCsq_pos)]
  refine Real.sqrt_le_sqrt ?_
  unfold radVkSq
  rw [← integral_const_mul]
  have hpt : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (‖deriv (fun y => (ζ y : ℂ) * f y) r‖ ^ 2 +
        (r⁻¹ ^ 2 + k ^ 2) * ‖(ζ r : ℂ) * f r‖ ^ 2) * r ≤
      Csq * ((‖deriv f r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) * r) := by
    intro r hr
    have hdζ : HasDerivAt (fun y => (ζ y : ℂ)) ((deriv ζ r : ℝ) : ℂ) r :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hζ.1.differentiable (by simp) r).hasDerivAt
    have hdf : HasDerivAt f (deriv f r) r :=
      ((hf.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have hprod : deriv (fun y => (ζ y : ℂ) * f y) r =
        ((deriv ζ r : ℝ) : ℂ) * f r + (ζ r : ℂ) * deriv f r := (hdζ.mul hdf).deriv
    rw [hprod]
    have h1 : ‖((deriv ζ r : ℝ) : ℂ) * f r + (ζ r : ℂ) * deriv f r‖ ^ 2 ≤
        2 * (M₁ ^ 2 * ‖f r‖ ^ 2 + M₀ ^ 2 * ‖deriv f r‖ ^ 2) := by
      have ha : ‖((deriv ζ r : ℝ) : ℂ) * f r‖ ≤ M₁ * ‖f r‖ := by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hM₁ r) (norm_nonneg _)
      have hb : ‖(ζ r : ℂ) * deriv f r‖ ≤ M₀ * ‖deriv f r‖ := by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hM₀ r) (norm_nonneg _)
      have htri : ‖((deriv ζ r : ℝ) : ℂ) * f r + (ζ r : ℂ) * deriv f r‖ ≤
          M₁ * ‖f r‖ + M₀ * ‖deriv f r‖ :=
        (norm_add_le _ _).trans (add_le_add ha hb)
      have hsq : ‖((deriv ζ r : ℝ) : ℂ) * f r + (ζ r : ℂ) * deriv f r‖ ^ 2 ≤
          (M₁ * ‖f r‖ + M₀ * ‖deriv f r‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (M₁ * ‖f r‖ - M₀ * ‖deriv f r‖)]
    have h2 : ‖(ζ r : ℂ) * f r‖ ^ 2 ≤ M₀ ^ 2 * ‖f r‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM₀ r) 2) (sq_nonneg _)
    have hrinv : 1 ≤ r⁻¹ ^ 2 + k ^ 2 := by
      have h1r : 1 < r⁻¹ := (one_lt_inv₀ hr.1).mpr hr.2
      nlinarith [sq_nonneg k]
    have h3 : M₁ ^ 2 * ‖f r‖ ^ 2 ≤ M₁ ^ 2 * ((r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) := by
      have hnn : 0 ≤ M₁ ^ 2 * ‖f r‖ ^ 2 := by positivity
      calc M₁ ^ 2 * ‖f r‖ ^ 2 = M₁ ^ 2 * (1 * ‖f r‖ ^ 2) := by ring
        _ ≤ M₁ ^ 2 * ((r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrinv (sq_nonneg _)) (sq_nonneg _)
    have h4 : (r⁻¹ ^ 2 + k ^ 2) * ‖(ζ r : ℂ) * f r‖ ^ 2 ≤
        M₀ ^ 2 * ((r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) := by
      have hpos : 0 ≤ r⁻¹ ^ 2 + k ^ 2 := by positivity
      calc (r⁻¹ ^ 2 + k ^ 2) * ‖(ζ r : ℂ) * f r‖ ^ 2
          ≤ (r⁻¹ ^ 2 + k ^ 2) * (M₀ ^ 2 * ‖f r‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hpos
        _ = M₀ ^ 2 * ((r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) := by ring
    have hmain : ‖((deriv ζ r : ℝ) : ℂ) * f r + (ζ r : ℂ) * deriv f r‖ ^ 2 +
        (r⁻¹ ^ 2 + k ^ 2) * ‖(ζ r : ℂ) * f r‖ ^ 2 ≤
        Csq * (‖deriv f r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) := by
      dsimp only [Csq]
      nlinarith [sq_nonneg ‖deriv f r‖, sq_nonneg ‖f r‖, sq_nonneg M₀, sq_nonneg M₁,
        show 0 ≤ (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2 by positivity]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmain (le_of_lt hr.1)
  have hint_lhs : IntegrableOn
      (fun r => (‖deriv (fun y => (ζ y : ℂ) * f y) r‖ ^ 2 +
        (r⁻¹ ^ 2 + k ^ 2) * ‖(ζ r : ℂ) * f r‖ ^ 2) * r) (Set.Ioo (0 : ℝ) 1) := by
    have hcore : IsRadialCore (fun y => (ζ y : ℂ) * f y) := by
      obtain ⟨δ, hδ0, _, hsub⟩ := exists_margin_of_tsupport_subset_Ioo hζ.2.1 hζ.2.2
      refine ⟨?_, ?_, ?_⟩
      · rw [contDiff_iff_contDiffAt]
        intro r
        by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
        · exact (Complex.ofRealCLM.contDiff.comp hζ.1).contDiffAt.mul
            (hf.contDiffAt (isOpen_Ioo.mem_nhds hr))
        · have hopen : IsOpen (Set.Icc δ (1 - δ))ᶜ := isClosed_Icc.isOpen_compl
          have hr' : r ∈ (Set.Icc δ (1 - δ))ᶜ := fun hmem =>
            hr ⟨lt_of_lt_of_le hδ0 hmem.1, lt_of_le_of_lt hmem.2 (by linarith)⟩
          have hev : (fun y => (ζ y : ℂ) * f y) =ᶠ[𝓝 r] fun _ => (0 : ℂ) := by
            filter_upwards [hopen.mem_nhds hr'] with y hy
            simp [eq_zero_of_not_mem_tsupport (fun h => hy (hsub h))]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact (hζ.2.1.comp_left Complex.ofReal_zero).mul_right
      · exact (tsupport_mul_subset_left).trans
          ((tsupport_comp_subset Complex.ofReal_zero _).trans hζ.2.2)
    exact radVkSq_integrable_of_isRadialCore k hcore
  exact setIntegral_mono_on hint_lhs (hint.const_mul Csq) measurableSet_Ioo hpt

/-- Oscillatory initial radial amplitude `oscDataR k a h χ` lies in `C^∞_c(0, 1)`. -/
theorem oscDataR_isRadialCore {k a h : ℝ} (_hh : h ≠ 0) {χ : ℝ → ℂ} (hχ : IsRadialCore χ) :
    IsRadialCore (oscDataR k a h χ) := by
  have hphase : ContDiff ℝ ∞ (fun r : ℝ =>
      (h : ℂ) * Complex.exp (Complex.I * ((a * radBaseB k r / h : ℝ) : ℂ))) := by
    have hB : ContDiff ℝ ∞ (fun r : ℝ => a * radBaseB k r / h) :=
      (contDiff_const.mul (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))).div_const h
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hB)))
  refine ⟨hphase.mul hχ.1, hχ.2.1.mul_left, tsupport_mul_subset_right.trans hχ.2.2⟩

/-- Uniform upper bound on the initial kinetic norm `‖u(0)‖_{H_k}` of oscillatory data `(1.5)`. -/
theorem oscDataR_modalHk_bound {χ : ℝ → ℂ} (hχ : IsRadialCore χ)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0 : ℝ) ∉ K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (_ha : a₀ ≤ a₁) :
    ∃ C > 0, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      modalHk (oscDataR k a h χ) (modalZ k (oscDataR k a h χ)) ≤ C := by
  obtain ⟨Mk0, hMk0⟩ := hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (fun k : ℝ => k) K)
  set Mk : ℝ := max Mk0 0
  have hMk : ∀ k ∈ K, ‖k‖ ≤ Mk := fun k hk => le_trans (hMk0 k hk) (le_max_left _ _)
  have hMk_nn : 0 ≤ Mk := le_max_right _ _
  have hk_min : ∃ m : ℝ, 0 < m ∧ ∀ k ∈ K, m ≤ |k| := by
    by_cases hne : K.Nonempty
    · obtain ⟨k₀, hk₀, hmin⟩ := hK.exists_isMinOn hne
        (continuous_abs : Continuous (fun k : ℝ => |k|)).continuousOn
      refine ⟨|k₀|, abs_pos.mpr (fun h0 => hK0 (h0 ▸ hk₀)), fun k hk => hmin hk⟩
    · refine ⟨1, zero_lt_one, fun k hk => False.elim (hne ⟨k, hk⟩)⟩
  obtain ⟨m, hm_pos, hm_le⟩ := hk_min
  have hint_χ := radVkSq_integrable_of_isRadialCore 1 hχ
  set V1 : ℝ := radVkSq 1 χ
  have hV1_nn : 0 ≤ V1 := radVkSq_nonneg 1 χ
  set C_sq : ℝ := m⁻¹ ^ 2 * (8 * a₁ ^ 2 * Mk ^ 2 + 2 + 1 + Mk ^ 2) * (V1 + 1)
  have hC_pos : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_pos, fun k hk a ha_mem h hh => ?_⟩
  have hk0 : k ≠ 0 := fun h0 => hK0 (h0 ▸ hk)
  have hosc := oscDataR_isRadialCore (k := k) (a := a) (ne_of_gt hh.1) hχ
  rw [modalHk_eq_radVk hk0 hosc]
  have hinv_le : |k|⁻¹ ≤ m⁻¹ := inv_anti₀ hm_pos (hm_le k hk)
  have hk_le : |k| ≤ Mk := by simpa [Real.norm_eq_abs] using hMk k hk
  have ha_le : |a| ≤ a₁ := by rw [abs_of_pos (lt_of_lt_of_le ha₀ ha_mem.1)]; exact ha_mem.2
  have hradVk_le : radVkSq k (oscDataR k a h χ) ≤ (8 * a₁ ^ 2 * Mk ^ 2 + 2 + 1 + Mk ^ 2) * V1 := by
    dsimp only [V1, radVkSq]
    rw [← integral_const_mul]
    refine setIntegral_mono_on (radVkSq_integrable_of_isRadialCore k hosc)
      (hint_χ.const_mul _) measurableSet_Ioo (fun r hr => ?_)
    have hderiv_osc : deriv (oscDataR k a h χ) r =
        Complex.exp (Complex.I * ((a * radBaseB k r / h : ℝ) : ℂ)) *
          (Complex.I * ((a * radBaseB' k r : ℝ) : ℂ) * χ r + (h : ℂ) * deriv χ r) := by
      have hB : HasDerivAt (fun y => a * radBaseB k y / h) (a * radBaseB' k r / h) r := by
        unfold radBaseB radBaseB' radBaseV
        have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * r) r := by
          convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r) using 1
          ring
        have h2 := ((h1.const_mul k).const_mul a).div_const h
        convert h2 using 1; ring
      have hexp : HasDerivAt
          (fun y => Complex.exp (Complex.I * ((a * radBaseB k y / h : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((a * radBaseB k r / h : ℝ) : ℂ)) *
            (Complex.I * ((a * radBaseB' k r / h : ℝ) : ℂ))) r := by
        have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hB).const_mul Complex.I
        exact h1.cexp
      have hχd : HasDerivAt χ (deriv χ r) r := (hχ.1.differentiable (by simp) r).hasDerivAt
      have hprod := (hexp.const_mul (h : ℂ)).mul hχd
      have hderiv_eq : deriv (oscDataR k a h χ) r =
          (h : ℂ) * (Complex.exp (Complex.I * ((a * radBaseB k r / h : ℝ) : ℂ)) *
            (Complex.I * ((a * radBaseB' k r / h : ℝ) : ℂ))) * χ r +
          (h : ℂ) * Complex.exp (Complex.I * ((a * radBaseB k r / h : ℝ) : ℂ)) * deriv χ r :=
        hprod.deriv
      rw [hderiv_eq]
      have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh.1)
      have hcancel : (h : ℂ) * ((a * radBaseB' k r / h : ℝ) : ℂ) = ((a * radBaseB' k r : ℝ) : ℂ) := by
        rw [Complex.ofReal_div]
        field_simp [hhC]
      linear_combination Complex.exp (Complex.I * ((a * radBaseB k r / h : ℝ) : ℂ)) *
        Complex.I * χ r * hcancel
    have hexp_norm : ‖Complex.exp (Complex.I * ((a * radBaseB k r / h : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hnorm_val : ‖oscDataR k a h χ r‖ = h * ‖χ r‖ := by
      unfold oscDataR
      rw [norm_mul, norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh.1]
    have hnorm_deriv : ‖deriv (oscDataR k a h χ) r‖ ≤ 2 * a₁ * Mk * ‖χ r‖ + ‖deriv χ r‖ := by
      rw [hderiv_osc, norm_mul, hexp_norm, one_mul]
      calc ‖Complex.I * ((a * radBaseB' k r : ℝ) : ℂ) * χ r + (h : ℂ) * deriv χ r‖
          ≤ ‖Complex.I * ((a * radBaseB' k r : ℝ) : ℂ) * χ r‖ + ‖(h : ℂ) * deriv χ r‖ :=
            norm_add_le _ _
        _ = |a * radBaseB' k r| * ‖χ r‖ + h * ‖deriv χ r‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh.1]
        _ ≤ 2 * a₁ * Mk * ‖χ r‖ + 1 * ‖deriv χ r‖ := by
            have hB' : |a * radBaseB' k r| ≤ 2 * a₁ * Mk := by
              unfold radBaseB'
              rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hr.1]
              have hr0 : 0 ≤ r := le_of_lt hr.1
              have hr1 : r ≤ 1 := le_of_lt hr.2
              have ha₁_nn : 0 ≤ a₁ := by linarith [ha₀, _ha]
              have h2kr : 0 ≤ 2 * |k| * r := by positivity
              calc |a| * (2 * |k| * r) ≤ a₁ * (2 * Mk * 1) := by
                    gcongr
                _ = 2 * a₁ * Mk := by ring
            gcongr
            exact hh.2
        _ = 2 * a₁ * Mk * ‖χ r‖ + ‖deriv χ r‖ := by ring
    have hnorm_deriv_sq : ‖deriv (oscDataR k a h χ) r‖ ^ 2 ≤
        8 * a₁ ^ 2 * Mk ^ 2 * ‖χ r‖ ^ 2 + 2 * ‖deriv χ r‖ ^ 2 := by
      have hsq : ‖deriv (oscDataR k a h χ) r‖ ^ 2 ≤ (2 * a₁ * Mk * ‖χ r‖ + ‖deriv χ r‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_deriv 2
      nlinarith [sq_nonneg (2 * a₁ * Mk * ‖χ r‖ - ‖deriv χ r‖)]
    have hrinv : 1 ≤ r⁻¹ ^ 2 + 1 ^ 2 := by
      have h1r : 1 < r⁻¹ := (one_lt_inv₀ hr.1).mpr hr.2
      nlinarith
    have hk_bound : r⁻¹ ^ 2 + k ^ 2 ≤ (1 + Mk ^ 2) * (r⁻¹ ^ 2 + 1 ^ 2) := by
      have hk2 : k ^ 2 ≤ Mk ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk_le 2
      nlinarith [sq_nonneg (r⁻¹ : ℝ)]
    have hh2 : h ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
    have h1 : (r⁻¹ ^ 2 + k ^ 2) * (h ^ 2 * ‖χ r‖ ^ 2) ≤
        (1 + Mk ^ 2) * ((r⁻¹ ^ 2 + 1 ^ 2) * ‖χ r‖ ^ 2) := by
      have hpos1 : 0 ≤ r⁻¹ ^ 2 + k ^ 2 := by positivity
      calc (r⁻¹ ^ 2 + k ^ 2) * (h ^ 2 * ‖χ r‖ ^ 2)
          ≤ (r⁻¹ ^ 2 + k ^ 2) * (1 * ‖χ r‖ ^ 2) := by gcongr
        _ = (r⁻¹ ^ 2 + k ^ 2) * ‖χ r‖ ^ 2 := by ring
        _ ≤ (1 + Mk ^ 2) * (r⁻¹ ^ 2 + 1 ^ 2) * ‖χ r‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hk_bound (sq_nonneg _)
        _ = (1 + Mk ^ 2) * ((r⁻¹ ^ 2 + 1 ^ 2) * ‖χ r‖ ^ 2) := by ring
    have h2 : 8 * a₁ ^ 2 * Mk ^ 2 * ‖χ r‖ ^ 2 ≤
        8 * a₁ ^ 2 * Mk ^ 2 * ((r⁻¹ ^ 2 + 1 ^ 2) * ‖χ r‖ ^ 2) := by
      calc 8 * a₁ ^ 2 * Mk ^ 2 * ‖χ r‖ ^ 2
          = 8 * a₁ ^ 2 * Mk ^ 2 * (1 * ‖χ r‖ ^ 2) := by ring
        _ ≤ 8 * a₁ ^ 2 * Mk ^ 2 * ((r⁻¹ ^ 2 + 1 ^ 2) * ‖χ r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrinv (sq_nonneg _)) (by positivity)
    have hmain : ‖deriv (oscDataR k a h χ) r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖oscDataR k a h χ r‖ ^ 2 ≤
        (8 * a₁ ^ 2 * Mk ^ 2 + 2 + 1 + Mk ^ 2) * (‖deriv χ r‖ ^ 2 + (r⁻¹ ^ 2 + 1 ^ 2) * ‖χ r‖ ^ 2) := by
      rw [hnorm_val, mul_pow]
      set X := ‖deriv χ r‖ ^ 2
      set Y := (r⁻¹ ^ 2 + 1 ^ 2) * ‖χ r‖ ^ 2
      have hX : 0 ≤ X := sq_nonneg _
      have hY : 0 ≤ Y := by positivity
      have hM : 0 ≤ 8 * a₁ ^ 2 * Mk ^ 2 := by positivity
      have hK2 : 0 ≤ Mk ^ 2 := sq_nonneg _
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmain (le_of_lt hr.1)
  have hradVk_nn : 0 ≤ radVk k (oscDataR k a h χ) := Real.sqrt_nonneg _
  calc |k|⁻¹ * radVk k (oscDataR k a h χ)
      ≤ m⁻¹ * radVk k (oscDataR k a h χ) := mul_le_mul_of_nonneg_right hinv_le hradVk_nn
    _ = Real.sqrt (m⁻¹ ^ 2 * radVkSq k (oscDataR k a h χ)) := by
        unfold radVk
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt C_sq := by
        refine Real.sqrt_le_sqrt ?_
        dsimp only [C_sq]
        have hfact : 0 ≤ 8 * a₁ ^ 2 * Mk ^ 2 + 2 + 1 + Mk ^ 2 := by positivity
        nlinarith [sq_nonneg m⁻¹]

end PipeRadialGrowth
