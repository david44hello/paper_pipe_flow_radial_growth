-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipeRadialGrowth.Defs.Core
public import PipeRadialGrowth.External.FourierPlancherelL1L2
public import PipeRadialGrowth.Proofs.RadialCore
public import PipeRadialGrowth.Proofs.ExpansionAndMain
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Section 1: Radial velocity gain `≥ c ν^{-1/3}` in periodic and infinite pipes (Corollary 1.2)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PipeRadialGrowth

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace FourierTransform SchwartzMap

private lemma rg_radL2Sq_nonneg (f : ℝ → ℂ) : 0 ≤ radL2Sq f := by
  unfold radL2Sq
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact mul_nonneg (sq_nonneg _) hr.1.le

private lemma rg_radL2_sq (f : ℝ → ℂ) : radL2 f ^ 2 = radL2Sq f :=
  Real.sq_sqrt (rg_radL2Sq_nonneg f)

private lemma rg_modal_sq (R Z : ℝ → ℂ) :
    modalHk R Z ^ 2 = radL2Sq R + radL2Sq Z := by
  exact Real.sq_sqrt (add_nonneg (rg_radL2Sq_nonneg R) (rg_radL2Sq_nonneg Z))

private lemma rg_rad_le_modal (R Z : ℝ → ℂ) : radL2 R ≤ modalHk R Z := by
  unfold radL2 modalHk modalHkSq
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (rg_radL2Sq_nonneg Z))

private lemma rg_integral_pos {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hi : IntegrableOn f s)
    (hn : ∀ x ∈ s, 0 ≤ f x) {p : ℝ}
    (hp : s ∈ 𝓝 p) (hf : ∀ᶠ x in 𝓝 p, f x ≠ 0) :
    0 < ∫ x in s, f x := by
  have hnn : 0 ≤ᵐ[volume.restrict s] f := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact hn x hx
  rw [integral_pos_iff_support_of_nonneg_ae hnn hi]
  rw [Measure.restrict_apply' hs]
  have hnb : Function.support f ∩ s ∈ 𝓝 p := inter_mem hf hp
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnb
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Real.ball_eq_Ioo, Real.volume_Ioo, ENNReal.ofReal_pos]
  linarith

private lemma rg_derivs_zero {f : ℝ → ℂ} {s : Set ℝ}
    (hs : IsClosed s) (hf : tsupport f ⊆ s) {r : ℝ} (hr : r ∉ s) :
    f r = 0 ∧ deriv f r = 0 ∧ deriv (deriv f) r = 0 := by
  have he : f =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [hs.isOpen_compl.mem_nhds hr] with y hy
    by_contra h
    exact hy (hf (subset_tsupport f h))
  have hd : deriv f =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    have hy' : f =ᶠ[𝓝 y] fun _ => 0 := hy
    rw [hy'.deriv_eq]
    simp
  refine ⟨he.eq_of_nhds, hd.eq_of_nhds, ?_⟩
  rw [hd.deriv_eq]
  simp

private lemma rg_core_support :
    tsupport coreBumpC ⊆ Icc (1 / 4 : ℝ) (3 / 4) := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  apply coreBump_tsupport
  apply subset_tsupport
  intro he
  apply hr
  simp [coreBumpC, he]

private lemma rg_data_support (k a h : ℝ) :
    tsupport (oscDataR k a h coreBumpC) ⊆ Icc (1 / 4 : ℝ) (3 / 4) := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  apply rg_core_support
  apply subset_tsupport
  intro he
  apply hr
  simp [oscDataR, he]

private lemma rg_uniform_support (k₀ k₁ a h : ℝ) :
    ∃ δ > 0, δ < 1 / 2 ∧ ∀ k ∈ Icc k₀ k₁,
      tsupport (oscDataR k a h coreBumpC) ⊆ Icc δ (1 - δ) := by
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  intro k _
  convert rg_data_support k a h using 1
  norm_num

private lemma rg_data_smooth (a h : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (fun k => oscDataR k a h coreBumpC)) := by
  have hχ := coreBumpC_isRadialCore.1
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
    (h : ℂ) * Complex.exp (Complex.I *
      Complex.ofRealCLM (a * (p.1 * (1 - p.2 ^ 2)) / h)) * coreBumpC p.2)
  fun_prop

private lemma rg_smooth_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  exact contDiffOn_univ.mp
    (hf.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))

private lemma rg_observer_bound {k₀ k₁ : ℝ} :
    ∃ M > 0, ∀ k ∈ Icc k₀ k₁, ∀ r : ℝ, ‖radDk k coreBumpC r‖ ≤ M := by
  have hχ := coreBumpC_isRadialCore.1
  have hd : ContDiff ℝ ∞ (deriv coreBumpC) := rg_smooth_deriv hχ
  have hdd : ContDiff ℝ ∞ (deriv (deriv coreBumpC)) := rg_smooth_deriv hd
  have hc : ContinuousOn (fun p : ℝ × ℝ => radDk p.1 coreBumpC p.2)
      (Icc k₀ k₁ ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro p hp
    have hp' : p.2 ≠ 0 := by linarith [hp.2.1]
    apply ContinuousAt.continuousWithinAt
    have h₀ := hχ.continuous
    have h₁ := hd.continuous
    have h₂ := hdd.continuous
    unfold radDk
    fun_prop (disch := assumption)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro k hk r
  by_cases hr : r ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · exact (hM (k, r) ⟨hk, hr⟩).trans (le_max_left _ _)
  · obtain ⟨h₀, h₁, h₂⟩ := rg_derivs_zero isClosed_Icc rg_core_support hr
    simp only [radDk, h₀, h₁, h₂, mul_zero, add_zero, sub_zero, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

private def rgWeight (b c a r : ℝ) : ℝ :=
  radBaseB' b r ^ 2 * expFactor c a r * coreBump r * coreBump r * r

private lemma rg_weight_continuous (b c a : ℝ) :
    Continuous (rgWeight b c a) := by
  have hχ := coreBump_isRealRadialCore.1.continuous
  unfold rgWeight expFactor radBaseB'
  fun_prop

private lemma rg_weight_integrable (b c a : ℝ) :
    IntegrableOn (rgWeight b c a) (Ioo (0 : ℝ) 1) :=
  ((rg_weight_continuous b c a).integrableOn_Icc).mono_set Ioo_subset_Icc_self

private lemma rg_weight_nonneg (b c a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ rgWeight b c a r := by
  have hχ := coreBump_nonneg r
  unfold rgWeight expFactor
  positivity

private lemma rg_weight_pos {b : ℝ} (hb : 0 < b) (c a : ℝ) :
    0 < ∫ r in Ioo (0 : ℝ) 1, rgWeight b c a r := by
  have hp : 0 < rgWeight b c a (1 / 2) := by
    have hχ := coreBump_pos_half
    unfold rgWeight expFactor radBaseB'
    have hn : -2 * b * (1 / 2 : ℝ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hb.ne') (by norm_num)
    positivity
  apply rg_integral_pos measurableSet_Ioo (rg_weight_integrable b c a)
    (fun r hr => rg_weight_nonneg b c a hr.1.le)
    (p := (1 / 2 : ℝ))
  · exact Ioo_mem_nhds (by norm_num) (by norm_num)
  · exact (rg_weight_continuous b c a).continuousAt.eventually_ne hp.ne'

private lemma rg_weight_mono {k₀ k₁ k a : ℝ}
    (hk₀ : 0 < k₀) (hk : k ∈ Icc k₀ k₁) (ha : 0 < a) :
    (∫ r in Ioo (0 : ℝ) 1, rgWeight k₀ k₁ a r) ≤
      ∫ r in Ioo (0 : ℝ) 1, rgWeight k k a r := by
  apply integral_mono_ae (rg_weight_integrable _ _ _) (rg_weight_integrable _ _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr₀ := hr.1
  have hk' := hk₀.trans_le hk.1
  have h₁ : radBaseB' k₀ r ^ 2 ≤ radBaseB' k r ^ 2 := by
    unfold radBaseB'
    rw [show -2 * k₀ * r = -(2 * k₀ * r) by ring,
      show -2 * k * r = -(2 * k * r) by ring, neg_sq, neg_sq]
    gcongr
    exact hk.1
  have h₂ : radBaseB' k r ^ 2 ≤ radBaseB' k₁ r ^ 2 := by
    unfold radBaseB'
    rw [show -2 * k * r = -(2 * k * r) by ring,
      show -2 * k₁ * r = -(2 * k₁ * r) by ring, neg_sq, neg_sq]
    gcongr
    exact hk.2
  have he : expFactor k₁ a r ≤ expFactor k a r := by
    unfold expFactor
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by norm_num))
  have hχ := coreBump_nonneg r
  have he₀ : 0 ≤ expFactor k₁ a r := (Real.exp_pos _).le
  unfold rgWeight
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul h₁ he he₀ (sq_nonneg _)) hχ) hχ) hr₀.le

private lemma rg_weight_complex (k a : ℝ) :
    (∫ r in Ioo (0 : ℝ) 1,
      (((radBaseB' k r ^ 2 * expFactor k a r : ℝ) : ℂ) *
        coreBumpC r * coreBumpC r * (r : ℂ))) =
      ((∫ r in Ioo (0 : ℝ) 1, rgWeight k k a r : ℝ) : ℂ) := by
  calc
    _ = ∫ r in Ioo (0 : ℝ) 1, Complex.ofRealCLM (rgWeight k k a r) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r _
      simp [rgWeight, coreBumpC]
    _ = _ := Complex.ofRealCLM.integral_comp_comm
      (rg_weight_integrable k k a)

private lemma rg_pair_estimate {f g : ℝ → ℂ} {d h M : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hM : 0 < M)
    (hf : IntegrableOn (fun r => ‖f r‖ ^ 2 * r) (Ioo (0 : ℝ) 1))
    (hg : ∀ r, ‖g r‖ ≤ M) (hp : d ≤ h * ‖radPair f g‖) :
    d / M * h⁻¹ ≤ radL2 f := by
  let A := (h * M) ^ 2
  have hi : IntegrableOn (fun r => A * (‖f r‖ ^ 2 * r) + d ^ 2)
      (Ioo (0 : ℝ) 1) := by
    exact (hf.const_mul A).add (integrableOn_const (by simp))
  have hb : ‖((2 * d * h : ℝ) : ℂ) * radPair f g‖ ≤
      ∫ r in Ioo (0 : ℝ) 1, A * (‖f r‖ ^ 2 * r) + d ^ 2 := by
    unfold radPair
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le hi
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr₀ := hr.1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * d * h),
      abs_of_pos hr₀]
    calc
      _ ≤ 2 * d * h * (‖f r‖ * M * r) := by
        gcongr
        exact hg r
      _ ≤ _ := by
        dsimp [A]
        nlinarith [mul_nonneg (sq_nonneg (h * M * ‖f r‖ - d)) hr₀.le,
          mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hr.2.le)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * d * h),
    integral_add (hf.const_mul A) (integrableOn_const (by simp)),
    integral_const_mul, setIntegral_const] at hb
  have hv : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Ioo]
  rw [hv, one_smul] at hb
  have hsq : d ^ 2 ≤ (h * M) ^ 2 * radL2Sq f := by
    change 2 * d * h * ‖radPair f g‖ ≤ A * radL2Sq f + d ^ 2 at hb
    dsimp [A] at hb
    nlinarith [mul_le_mul_of_nonneg_left hp hd.le]
  rw [← rg_radL2_sq] at hsq
  have hrad : 0 ≤ radL2 f := Real.sqrt_nonneg _
  have hmul : d ≤ h * M * radL2 f := by
    nlinarith [show 0 ≤ h * M * radL2 f by positivity]
  rw [← div_eq_mul_inv, div_le_iff₀ hh, div_le_iff₀ hM]
  nlinarith

private lemma rg_data_positive {k a h : ℝ} (hh : 0 < h) :
    0 < modalHk (oscDataR k a h coreBumpC)
      (modalZ k (oscDataR k a h coreBumpC)) := by
  let R := oscDataR k a h coreBumpC
  have hR : IsRadialCore R := oscDataR_isRadialCore hh.ne' coreBumpC_isRadialCore
  have hc : Continuous (fun r => ‖R r‖ ^ 2 * r) :=
    (hR.1.continuous.norm.pow 2).mul continuous_id
  have hn : R (1 / 2) ≠ 0 := by
    have hχ : coreBumpC (1 / 2) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr coreBump_pos_half.ne'
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
      (Complex.exp_ne_zero _)) hχ
  have he : ‖R (1 / 2)‖ ^ 2 * (1 / 2 : ℝ) ≠ 0 := by
    have := norm_pos_iff.mpr hn
    positivity
  have hp : 0 < radL2Sq R := by
    apply rg_integral_pos measurableSet_Ioo
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (fun r hr => mul_nonneg (sq_nonneg _) hr.1.le) (p := (1 / 2 : ℝ))
    · exact Ioo_mem_nhds (by norm_num) (by norm_num)
    · exact hc.continuousAt.eventually_ne he
  exact (Real.sqrt_pos.2 hp).trans_le (rg_rad_le_modal R (modalZ k R))

private lemma rg_uniform_gain (F : ModalLinearFlow)
    {a k₀ k₁ : ℝ} (ha : 0 < a) (hk₀ : 0 < k₀) :
    ∃ b > 0, ∃ M > 0, ∃ ν₀ > 0,
      ∀ ν ∈ Ioo (0 : ℝ) ν₀, ∀ k ∈ Icc k₀ k₁,
        let h := ν ^ (1 / 3 : ℝ)
        let R := oscDataR k a h coreBumpC
        0 < modalHk R (modalZ k R) ∧
        modalHk R (modalZ k R) ≤ M ∧
        b * ν ^ (-(1 / 3 : ℝ)) ≤ radL2 (F.solR ν k R (a / h)) := by
  have hK : IsCompact (Icc k₀ k₁) := isCompact_Icc
  have hK₀ : (0 : ℝ) ∉ Icc k₀ k₁ := fun h => hk₀.not_ge h.1
  obtain ⟨C, hC, ε, hε, hfirst⟩ :=
    theorem_1_1_first_order_proof F coreBumpC_isRadialCore coreBumpC_isRadialCore
      hK hK₀ ha le_rfl
  obtain ⟨M, hM, hbound⟩ :=
    oscDataR_modalHk_bound coreBumpC_isRadialCore hK hK₀ ha le_rfl
  obtain ⟨D, hD, hobs⟩ := rg_observer_bound (k₀ := k₀) (k₁ := k₁)
  let J := ∫ r in Ioo (0 : ℝ) 1, rgWeight k₀ k₁ a r
  have hJ : 0 < J := rg_weight_pos hk₀ k₁ a
  let d := a ^ 2 * J / 2
  have hd : 0 < d := by unfold d; positivity
  let η := min 1 (d / C)
  have hη : 0 < η := lt_min zero_lt_one (div_pos hd hC)
  refine ⟨d / D, div_pos hd hD, M, hM, min ε (η ^ 3),
    lt_min hε (pow_pos hη _), ?_⟩
  intro ν hν k hk
  let h := ν ^ (1 / 3 : ℝ)
  let R := oscDataR k a h coreBumpC
  have hν₀ := hν.1
  have hh : 0 < h := Real.rpow_pos_of_pos hν₀ _
  have hh3 : h ^ 3 = ν := by
    unfold h
    rw [← Real.rpow_natCast (ν ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hν₀.le]
    norm_num
  have hhη : h < η := by
    by_contra! he
    have hpow := pow_le_pow_left₀ hη.le he 3
    rw [hh3] at hpow
    exact (lt_of_lt_of_le hν.2 (min_le_right _ _)).not_ge hpow
  have hh₁ : h ≤ 1 := hhη.le.trans (min_le_left _ _)
  have hsmall : C * h ≤ d := by
    have ht : h ≤ d / C := hhη.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hC] at ht
    rwa [mul_comm]
  have hk' := hk₀.trans_le hk.1
  have hR : IsRadialCore R := oscDataR_isRadialCore hh.ne' coreBumpC_isRadialCore
  refine ⟨rg_data_positive hh, hbound k hk a ⟨le_rfl, le_rfl⟩ h ⟨hh, hh₁⟩, ?_⟩
  have hν' : ν ∈ Ioo (0 : ℝ) ε :=
    ⟨hν.1, lt_of_lt_of_le hν.2 (min_le_left _ _)⟩
  have he := hfirst ν hν' k hk a ⟨le_rfl, le_rfl⟩
  let S := F.solR ν k R (a / h)
  let q := radPair S (radDk k coreBumpC)
  let I := ∫ r in Ioo (0 : ℝ) 1, rgWeight k k a r
  have hI : J ≤ I := rg_weight_mono hk₀ hk ha
  have hI₀ : 0 < I := hJ.trans_le hI
  have he' : ‖(h : ℂ) * q - (-(a ^ 2 : ℂ)) * (I : ℂ)‖ ≤ C * h := by
    dsimp only at he
    rw [rg_weight_complex] at he
    exact he
  have hn := norm_sub_norm_le ((-(a ^ 2 : ℂ)) * (I : ℂ)) ((h : ℂ) * q)
  rw [norm_sub_rev] at hn
  have ht := hn.trans (he'.trans hsmall)
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, abs_of_pos hI₀, abs_of_pos hh] at ht
  have hp : d ≤ h * ‖q‖ := by
    have hj := mul_le_mul_of_nonneg_left hI (sq_nonneg a)
    dsimp [d] at ht ⊢
    linarith
  have hi := (F.sol_slice_integrable hν₀ hk'.ne' hR (a / h)
    (div_nonneg ha.le hh.le)).1
  rw [Real.rpow_neg hν₀.le]
  exact rg_pair_estimate hd hh hD hi (hobs k hk) hp

private def rgLift (U W : ℝ → ℝ → ℝ) (x : Space2) (z : ℝ) : Space3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j =>
    match j with
    | ⟨0, _⟩ => U (rad2 x) z * (x 0 / rad2 x)
    | ⟨1, _⟩ => U (rad2 x) z * (x 1 / rad2 x)
    | ⟨2, _⟩ => W (rad2 x) z

private def rgWave (k : ℝ) (R : ℝ → ℂ) (r z : ℝ) : ℝ :=
  2 * (Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * R r).re

private def rgPacket (φ : ℝ → ℝ) (R : ℝ → ℝ → ℂ) (r z : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) *
    (∫ k : ℝ, Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) *
      ((φ k : ℂ) * R k r)).re

private lemma rg_mode_eq (k : ℝ) (R Z : ℝ → ℂ) :
    realPeriodicMode k R Z = rgLift (rgWave k R) (rgWave k Z) := by
  funext x z
  ext j
  fin_cases j <;> by_cases hr : rad2 x = 0 <;>
    simp [realPeriodicMode, rgLift, rgWave, hr]

private lemma rg_packet_eq (φ : ℝ → ℝ) (R Z : ℝ → ℝ → ℂ) :
    realBandPacket φ R Z = rgLift (rgPacket φ R) (rgPacket φ Z) := by
  funext x z
  ext j
  fin_cases j <;> by_cases hr : rad2 x = 0 <;>
    simp [realBandPacket, rgLift, rgPacket, hr]

private lemma rg_rad_sq (x : Space2) :
    rad2 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma rg_rad_mem {x : Space2} (hx : x ∈ Disk) (hr : rad2 x ≠ 0) :
    rad2 x ∈ Ioo (0 : ℝ) 1 := by
  have h₀ : 0 ≤ rad2 x := Real.sqrt_nonneg _
  change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
  exact ⟨lt_of_le_of_ne h₀ (Ne.symm hr), by nlinarith [rg_rad_sq x]⟩

private lemma rg_lift_radial (U W : ℝ → ℝ → ℝ) (c : ℝ) (x : Space2) (z : ℝ) :
    radialComp (fun y s => c • rgLift U W y s) x z =
      if rad2 x = 0 then 0 else c * U (rad2 x) z := by
  unfold radialComp
  split_ifs with hr
  · rfl
  · change (x 0 * (c * (U (rad2 x) z * (x 0 / rad2 x))) +
        x 1 * (c * (U (rad2 x) z * (x 1 / rad2 x)))) / rad2 x =
        c * U (rad2 x) z
    have hs := rg_rad_sq x
    field_simp
    linear_combination -(c * U (rad2 x) z) * hs

private lemma rg_lift_axis (U W : ℝ → ℝ → ℝ) (c : ℝ) :
    IsAxisymmetricNoSwirl (fun x z => c • rgLift U W x z) := by
  constructor
  · intro x _ z
    unfold swirlComp
    split_ifs
    · rfl
    · change (-x 1 * (c * (U (rad2 x) z * (x 0 / rad2 x))) +
          x 0 * (c * (U (rad2 x) z * (x 1 / rad2 x)))) / rad2 x = 0
      ring
  · intro x y _ _ hxy z
    constructor
    · rw [rg_lift_radial, rg_lift_radial, hxy]
    · change c * W (rad2 x) z = c * W (rad2 y) z
      rw [hxy]

private lemma rg_lift_noslip {U W : ℝ → ℝ → ℝ}
    (hU : ∀ z, U 1 z = 0) (hW : ∀ z, W 1 z = 0) (c : ℝ) :
    IsNoSlipPipe (fun x z => c • rgLift U W x z) := by
  intro x hx z
  have hr : rad2 x = 1 := by simp [rad2, hx]
  ext j
  fin_cases j <;> simp [rgLift, hr, hU, hW]

private lemma rg_lift_norm (U W : ℝ → ℝ → ℝ) {x : Space2}
    (hr : rad2 x ≠ 0) (z : ℝ) :
    ‖rgLift U W x z‖ ^ 2 = U (rad2 x) z ^ 2 + W (rad2 x) z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  change (U (rad2 x) z * (x 0 / rad2 x)) ^ 2 +
      (U (rad2 x) z * (x 1 / rad2 x)) ^ 2 + W (rad2 x) z ^ 2 = _
  calc
    _ = U (rad2 x) z ^ 2 * ((x 0 ^ 2 + x 1 ^ 2) / rad2 x ^ 2) +
        W (rad2 x) z ^ 2 := by
          simp only [mul_pow, div_pow]
          ring
    _ = _ := by rw [← rg_rad_sq, div_self (pow_ne_zero _ hr), mul_one]

private def rgCompatible (U W : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry U) ∧
  ContDiff ℝ ∞ (Function.uncurry W) ∧
  (∀ r ∉ Icc (1 / 4 : ℝ) (3 / 4), ∀ z, U r z = 0 ∧ W r z = 0) ∧
  ∀ r : ℝ, 0 < r → ∀ z : ℝ,
    deriv (fun s => U s z) r + U r z / r + deriv (W r) z = 0

private lemma rg_rad_continuous : Continuous rad2 := by
  unfold rad2
  fun_prop

private lemma rg_lift_near_axis {U W : ℝ → ℝ → ℝ}
    (h : rgCompatible U W) (c : ℝ) {x : Space2} (hx : rad2 x < 1 / 4)
    (z : ℝ) : c • rgLift U W x z = 0 := by
  obtain ⟨hu, hw⟩ := h.2.2.1 (rad2 x) (fun hm => hx.not_ge hm.1) z
  ext i
  fin_cases i <;> simp [rgLift, hu, hw]

private lemma rg_lift_smooth {U W : ℝ → ℝ → ℝ} (h : rgCompatible U W)
    (c : ℝ) :
    ContDiff ℝ ∞ (fun p : Space2 × ℝ => c • rgLift U W p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hr : rad2 p.1 = 0
  · have he : (fun q : Space2 × ℝ => c • rgLift U W q.1 q.2) =ᶠ[𝓝 p]
        fun _ => (0 : Space3) := by
      have ht : rad2 p.1 < 1 / 4 := by rw [hr]; norm_num
      filter_upwards [(rg_rad_continuous.comp continuous_fst).continuousAt
        (gt_mem_nhds ht)] with q hq
      exact rg_lift_near_axis h c hq q.2
    exact contDiffAt_const.congr_of_eventuallyEq he
  have hrad : ContDiffAt ℝ ∞ (fun q : Space2 × ℝ => rad2 q.1) p := by
    have hn : p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := by
      rw [← rg_rad_sq]
      exact pow_ne_zero _ hr
    unfold rad2
    fun_prop (disch := assumption)
  have hmap : ContDiffAt ℝ ∞ (fun q : Space2 × ℝ => (rad2 q.1, q.2)) p :=
    hrad.prodMk contDiffAt_snd
  have hu : ContDiffAt ℝ ∞ (fun q : Space2 × ℝ => U (rad2 q.1) q.2) p :=
    h.1.contDiffAt.comp p hmap
  have hw : ContDiffAt ℝ ∞ (fun q : Space2 × ℝ => W (rad2 q.1) q.2) p :=
    h.2.1.contDiffAt.comp p hmap
  have hcoord (i : Fin 2) :
      ContDiffAt ℝ ∞ (fun q : Space2 × ℝ => q.1 i) p := by
    fun_prop
  have hpi : ContDiffAt ℝ ∞ (fun q : Space2 × ℝ => fun i : Fin 3 => (c • rgLift U W q.1 q.2) i) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · change ContDiffAt ℝ ∞ (fun q : Space2 × ℝ =>
        c * (U (rad2 q.1) q.2 * (q.1 0 / rad2 q.1))) p
      exact contDiffAt_const.mul (hu.mul ((hcoord 0).div hrad hr))
    · change ContDiffAt ℝ ∞ (fun q : Space2 × ℝ =>
        c * (U (rad2 q.1) q.2 * (q.1 1 / rad2 q.1))) p
      exact contDiffAt_const.mul (hu.mul ((hcoord 1).div hrad hr))
    · change ContDiffAt ℝ ∞ (fun q : Space2 × ℝ => c * W (rad2 q.1) q.2) p
      exact contDiffAt_const.mul hw
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp p hpi

private lemma rg_partial_path (i : Fin 2) {f : Space2 → ℝ} {x : Space2}
    (hf : DifferentiableAt ℝ f x) :
    partial2 i f x =
      deriv (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ))) 0 := by
  let v : Space2 := EuclideanSpace.single i (1 : ℝ)
  have hp : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hp).deriv.symm

private lemma rg_lift_partial {U : ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ ∞ (Function.uncurry U))
    (c z : ℝ) (x : Space2) (i : Fin 2) (hr : rad2 x ≠ 0)
    (hd : DifferentiableAt ℝ
      (fun y : Space2 => c * (U (rad2 y) z * (y i / rad2 y))) x) :
    partial2 i (fun y => c * (U (rad2 y) z * (y i / rad2 y))) x =
      c * (deriv (fun s => U s z) (rad2 x) * (x i / rad2 x) * (x i / rad2 x) +
        U (rad2 x) z * ((1 * rad2 x - x i * (x i / rad2 x)) / rad2 x ^ 2)) := by
  rw [rg_partial_path i hd]
  let v : Space2 := EuclideanSpace.single i (1 : ℝ)
  let p := fun s : ℝ => x + s • v
  have hp : p 0 = x := by simp [p]
  have hxi (j : Fin 2) : HasDerivAt (fun s => p s j) (v j) 0 := by
    change HasDerivAt (fun s : ℝ => x j + s * v j) (v j) 0
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (x j)
  have hn : p 0 0 ^ 2 + p 0 1 ^ 2 ≠ 0 := by
    rw [hp, ← rg_rad_sq]
    exact pow_ne_zero _ hr
  have hrp : HasDerivAt (fun s => rad2 (p s)) (x i / rad2 x) 0 := by
    have hsq : HasDerivAt (fun s => p s 0 ^ 2 + p s 1 ^ 2)
        (2 * p 0 0 * v 0 + 2 * p 0 1 * v 1) 0 := by
      convert ((hxi 0).pow 2).add ((hxi 1).pow 2) using 1
      ring
    have hrad_eq : (fun s => rad2 (p s)) = fun s => √(p s 0 ^ 2 + p s 1 ^ 2) := rfl
    rw [hrad_eq]
    convert hsq.sqrt hn using 1
    have hrad0 : √(p 0 0 ^ 2 + p 0 1 ^ 2) = rad2 x := by rw [hp]; rfl
    rw [hrad0, hp]
    fin_cases i
    · have hv0 : v 0 = 1 := by simp [v]
      have hv1 : v 1 = 0 := by simp [v]
      change x 0 / rad2 x = (2 * x 0 * v 0 + 2 * x 1 * v 1) / (2 * rad2 x)
      rw [hv0, hv1]; ring
    · have hv0 : v 0 = 0 := by simp [v]
      have hv1 : v 1 = 1 := by simp [v]
      change x 1 / rad2 x = (2 * x 0 * v 0 + 2 * x 1 * v 1) / (2 * rad2 x)
      rw [hv0, hv1]; ring
  have hvi : v i = 1 := by simp [v]
  have hu : ContDiff ℝ ∞ (fun s => U s z) :=
    hU.comp (contDiff_id.prodMk contDiff_const)
  have hdu : HasDerivAt (fun s => U s z) (deriv (fun s => U s z) (rad2 x))
      (rad2 (p 0)) := by
    rw [hp]
    exact (hu.differentiable (by simp) _).hasDerivAt
  have hrp₀ : rad2 (p 0) ≠ 0 := by rwa [hp]
  have hh := ((hdu.comp 0 hrp).mul ((hxi i).div hrp hrp₀)).const_mul c
  have hfun : (fun y : ℝ => c * (((fun s => U s z) ∘ fun s => rad2 (p s)) *
      ((fun s => p s i) / fun s => rad2 (p s))) y) =
      fun s => c * (U (rad2 (p s)) z * (p s i / rad2 (p s))) := rfl
  rw [hfun] at hh
  simpa only [hp, hvi, p, v, Pi.div_apply, Function.comp_apply] using hh.deriv

private lemma rg_lift_regular {U W : ℝ → ℝ → ℝ} (h : rgCompatible U W)
    (c : ℝ) :
    IsSmoothInfinitePipeField (fun x z => c • rgLift U W x z) ∧
    IsDivFreePipe (fun x z => c • rgLift U W x z) := by
  have hsm := rg_lift_smooth h c
  refine ⟨hsm, ?_⟩
  intro x _ z
  by_cases hr : rad2 x = 0
  · have ht : rad2 x < 1 / 4 := by rw [hr]; norm_num
    have he (i : Fin 3) :
        (fun y => (c • rgLift U W y z) i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [rg_rad_continuous.continuousAt (gt_mem_nhds ht)] with y hy
      rw [rg_lift_near_axis h c hy]
      rfl
    have hz : (fun s => (c • rgLift U W x s) 2) = fun _ => (0 : ℝ) := by
      funext s
      rw [rg_lift_near_axis h c ht]
      rfl
    unfold partial2
    rw [(he 0).fderiv_eq, (he 1).fderiv_eq, hz]
    simp
  have hpos : 0 < rad2 x :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
  have hrad_c : ContDiffAt ℝ ∞ rad2 x := by
    have hn : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by rw [← rg_rad_sq]; exact pow_ne_zero _ hr
    unfold rad2
    fun_prop (disch := assumption)
  have hu_c : ContDiffAt ℝ ∞ (fun y => U (rad2 y) z) x :=
    h.1.contDiffAt.comp x (hrad_c.prodMk contDiffAt_const)
  have hx0_c : ContDiffAt ℝ ∞ (fun y : Space2 => y 0) x := by fun_prop
  have hx1_c : ContDiffAt ℝ ∞ (fun y : Space2 => y 1) x := by fun_prop
  have h0eq : (fun y => (c • rgLift U W y z) 0) =
      fun y => c * (U (rad2 y) z * (y 0 / rad2 y)) := by
    funext y; simp [rgLift]
  have h1eq : (fun y => (c • rgLift U W y z) 1) =
      fun y => c * (U (rad2 y) z * (y 1 / rad2 y)) := by
    funext y; simp [rgLift]
  have h2eq : (fun s => (c • rgLift U W x s) 2) =
      fun s => c * W (rad2 x) s := by
    funext s; simp [rgLift]
  have hd0 : DifferentiableAt ℝ (fun y => c * (U (rad2 y) z * (y 0 / rad2 y))) x :=
    (contDiffAt_const.mul (hu_c.mul (hx0_c.div hrad_c hr))).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (fun y => c * (U (rad2 y) z * (y 1 / rad2 y))) x :=
    (contDiffAt_const.mul (hu_c.mul (hx1_c.div hrad_c hr))).differentiableAt (by simp)
  have hw : ContDiff ℝ ∞ (W (rad2 x)) :=
    h.2.1.comp (contDiff_const.prodMk contDiff_id)
  have hdw := ((hw.differentiable (by simp) z).hasDerivAt).const_mul c
  rw [h0eq, h1eq, h2eq]
  rw [rg_lift_partial h.1 c z x 0 hr hd0,
    rg_lift_partial h.1 c z x 1 hr hd1, hdw.deriv]
  let d := deriv (fun s => U s z) (rad2 x)
  let u := U (rad2 x) z
  let w := deriv (W (rad2 x)) z
  have hdiv : d + u / rad2 x + w = 0 := h.2.2.2 _ hpos z
  calc
    _ = c * ((d - u / rad2 x) * ((x 0 ^ 2 + x 1 ^ 2) / rad2 x ^ 2) +
        2 * (u / rad2 x) + w) := by
      dsimp [d, u, w]
      field_simp; ring
    _ = 0 := by
      rw [← rg_rad_sq, div_self (pow_ne_zero _ hr)]
      linear_combination c * hdiv

private lemma rg_lift_properties {U W : ℝ → ℝ → ℝ} (h : rgCompatible U W)
    (c : ℝ) :
    IsSmoothInfinitePipeField (fun x z => c • rgLift U W x z) ∧
    IsAxisymmetricNoSwirl (fun x z => c • rgLift U W x z) ∧
    IsNoSlipPipe (fun x z => c • rgLift U W x z) ∧
    IsDivFreePipe (fun x z => c • rgLift U W x z) := by
  have hr := rg_lift_regular h c
  have h₁ := h.2.2.1 1 (by norm_num)
  exact ⟨hr.1, rg_lift_axis U W c,
    rg_lift_noslip (fun z => (h₁ z).1) (fun z => (h₁ z).2) c, hr.2⟩

private lemma rg_modalZ_zero {R : ℝ → ℂ}
    (hR : tsupport R ⊆ Icc (1 / 4 : ℝ) (3 / 4))
    (k : ℝ) {r : ℝ} (hr : r ∉ Icc (1 / 4 : ℝ) (3 / 4)) :
    R r = 0 ∧ modalZ k R r = 0 := by
  obtain ⟨h₀, h₁, _⟩ := rg_derivs_zero isClosed_Icc hR hr
  exact ⟨h₀, by simp [modalZ, h₀, h₁]⟩

private lemma rg_modalZ_smooth {R : ℝ → ℂ} (hR : IsRadialCore R)
    (hs : tsupport R ⊆ Icc (1 / 4 : ℝ) (3 / 4)) (k : ℝ) :
    ContDiff ℝ ∞ (modalZ k R) := by
  have h₀ := hR.1
  have h₁ : ContDiff ℝ ∞ (deriv R) := rg_smooth_deriv h₀
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r = 0
  · subst r
    have he : modalZ k R =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
      exact (rg_modalZ_zero hs k (r := y) (fun h => hy.not_ge h.1)).2
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    change ContDiffAt ℝ ∞ (fun s =>
      -(deriv R s + R s / Complex.ofRealCLM s) / (Complex.I * (k : ℂ))) r
    have hd : ContDiffAt ℝ ∞ (deriv R) r := h₁.contDiffAt
    have hdiv : ContDiffAt ℝ ∞ (fun s => R s / Complex.ofRealCLM s) r :=
      h₀.contDiffAt.mul ((Complex.ofRealCLM.contDiff.contDiffAt (x := r)).inv hr')
    exact (hd.add hdiv).neg.div_const _

private lemma rg_wave_div {R : ℝ → ℂ} (hR : IsRadialCore R)
    {k : ℝ} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    deriv (fun s => rgWave k R s z) r + rgWave k R r z / r +
      deriv (rgWave k (modalZ k R) r) z = 0 := by
  let e := Complex.exp (Complex.I * ((k * z : ℝ) : ℂ))
  have hdR := (hR.1.differentiable (by simp) r).hasDerivAt
  have h₁ : HasDerivAt (fun s => rgWave k R s z)
      (2 * (e * deriv R r).re) r := by
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
      (hdR.const_mul e)).const_mul 2
  have hd : HasDerivAt (fun s : ℝ => Complex.I * ((k * s : ℝ) : ℂ))
      (Complex.I * (k : ℂ)) z := by
    have ht := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_id' z).const_mul k)).const_mul Complex.I
    simpa using ht
  have h₂ : HasDerivAt (rgWave k (modalZ k R) r)
      (2 * (e * (Complex.I * (k : ℂ)) * modalZ k R r).re) z := by
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
      (hd.cexp.mul_const (modalZ k R r))).const_mul 2
  have hne : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have he : e * (Complex.I * (k : ℂ)) * modalZ k R r =
      -(e * deriv R r) - e * R r / (r : ℂ) := by
    unfold modalZ
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
    ring
  rw [h₁.deriv, h₂.deriv, he]
  change 2 * (e * deriv R r).re + 2 * (e * R r).re / r +
    2 * (-(e * deriv R r) - e * R r / (r : ℂ)).re = 0
  simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofReal_re]
  ring

private lemma rg_wave_compatible {R : ℝ → ℂ} (hR : IsRadialCore R)
    (hs : tsupport R ⊆ Icc (1 / 4 : ℝ) (3 / 4))
    {k : ℝ} (hk : k ≠ 0) :
    rgCompatible (rgWave k R) (rgWave k (modalZ k R)) := by
  have h₀ := hR.1
  have h₁ := rg_modalZ_smooth hR hs k
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      2 * Complex.reCLM (Complex.exp (Complex.I *
        Complex.ofRealCLM (k * p.2)) * R p.1))
    fun_prop
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      2 * Complex.reCLM (Complex.exp (Complex.I *
        Complex.ofRealCLM (k * p.2)) * modalZ k R p.1))
    fun_prop
  · intro r hr z
    obtain ⟨hR₀, hZ₀⟩ := rg_modalZ_zero hs k hr
    simp [rgWave, hR₀, hZ₀]
  · intro r hr z
    exact rg_wave_div hR hk hr z

private lemma rg_wave_formula (k : ℝ) (R : ℝ → ℂ) (r z : ℝ) :
    rgWave k R r z =
      Real.cos (k * z) * (2 * (R r).re) + Real.sin (k * z) * (-2 * (R r).im) := by
  simp [rgWave, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]; ring

private lemma rg_supported_mode (k : ℝ) (R Z : ℝ → ℂ) (c : ℝ) :
    SupportedOnPeriodicModes k (fun x z => c • realPeriodicMode k R Z x z) := by
  rw [rg_mode_eq]
  refine ⟨fun x => c • rgLift (fun r _ => 2 * (R r).re)
      (fun r _ => 2 * (Z r).re) x 0,
    fun x => c • rgLift (fun r _ => -2 * (R r).im)
      (fun r _ => -2 * (Z r).im) x 0, ?_⟩
  intro x z
  ext j
  fin_cases j <;> simp [rgLift, rg_wave_formula] <;> ring

private lemma rg_periodic_of_supported {L : ℝ} (hL : 0 < L)
    {u : Space2 → ℝ → Space3} (hu : SupportedOnPeriodicModes (2 * Real.pi / L) u) :
    ∀ x z, u x (z + L) = u x z := by
  obtain ⟨A, B, hab⟩ := hu
  intro x z
  have he : 2 * Real.pi / L * (z + L) = 2 * Real.pi / L * z + 2 * Real.pi := by
    rw [mul_add, div_mul_cancel₀ _ hL.ne']
  rw [hab, hab x z, he, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma rg_wave_integral {L k : ℝ} (hL : 0 < L)
    (hk : k = 2 * Real.pi / L) (R : ℝ → ℂ) (r : ℝ) :
    (∫ z in Ioo (0 : ℝ) L, rgWave k R r z ^ 2) = 2 * L * ‖R r‖ ^ 2 := by
  have hk₀ : 0 < k := by rw [hk]; positivity
  let x := (R r).re
  let y := (R r).im
  let F := fun z : ℝ =>
    2 * (x ^ 2 + y ^ 2) * z +
      ((x ^ 2 - y ^ 2) / k) * Real.sin (2 * k * z) +
      (2 * x * y / k) * Real.cos (2 * k * z)
  have hder : ∀ z : ℝ, HasDerivAt F (rgWave k R r z ^ 2) z := by
    intro z
    have ht := (hasDerivAt_id' z).const_mul (2 * k)
    have h₀ := (hasDerivAt_id' z).const_mul (2 * (x ^ 2 + y ^ 2))
    have h₁ := ht.sin.const_mul ((x ^ 2 - y ^ 2) / k)
    have h₂ := ht.cos.const_mul (2 * x * y / k)
    convert (h₀.add h₁).add h₂ using 1
    rw [rg_wave_formula, mul_assoc (2 : ℝ) k z, Real.sin_two_mul, Real.cos_two_mul]
    change (Real.cos (k * z) * (2 * x) + Real.sin (k * z) * (-2 * y)) ^ 2 = _
    have trig := Real.sin_sq_add_cos_sq (k * z)
    field_simp
    nlinarith [congrArg (fun t : ℝ => 2 * k * (x ^ 2 + y ^ 2) * t) trig]
  have hc : Continuous (fun z => rgWave k R r z ^ 2) := by
    unfold rgWave
    fun_prop
  have heq : Ioo (0 : ℝ) L =ᵐ[volume] Ioc 0 L := by
    have hn : ∀ᵐ z : ℝ ∂volume, z ≠ L := by simp [ae_iff]
    filter_upwards [hn] with z hz
    change (0 < z ∧ z < L) ↔ (0 < z ∧ z ≤ L)
    exact and_congr_right fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h hz⟩
  rw [Measure.restrict_congr_set heq, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => hder z) (hc.intervalIntegrable _ _)]
  have hperiod : 2 * k * L = 2 * Real.pi + 2 * Real.pi := by
    rw [hk, mul_assoc, div_mul_cancel₀ _ hL.ne']
    ring
  have hnorm : ‖R r‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [x, y]
    ring
  unfold F
  rw [hperiod, Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_two_pi,
    Real.cos_two_pi, hnorm]
  simp; ring

private lemma rg_polar (f : Space2 → ℝ) (g : ℝ → ℝ)
    (he : ∀ x ∈ Disk, rad2 x ≠ 0 → f x = g (rad2 x)) :
    (∫ x in Disk, f x) = 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, g r * r := by
  let e : Space2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have hmp : MeasurePreserving e (volume : Measure Space2) (volume : Measure (ℝ × ℝ)) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_toLp (Fin 2)).symm
  have hDisk_meas : MeasurableSet Disk := by
    have hopen : IsOpen Disk := by
      change IsOpen {x : Space2 | x 0 ^ 2 + x 1 ^ 2 < 1}
      exact isOpen_lt (by fun_prop) continuous_const
    exact hopen.measurableSet
  rw [← integral_indicator hDisk_meas]
  have hpush : (∫ x : Space2, Disk.indicator f x) =
      ∫ y : ℝ × ℝ, Disk.indicator f (e.symm y) := by
    have h := hmp.integral_comp' (g := fun y => Disk.indicator f (e.symm y))
    simpa [Function.comp_def, e.symm_apply_apply] using h
  rw [hpush, ← integral_comp_polarCoord_symm, polarCoord_target]
  have hcongr : EqOn (fun p : ℝ × ℝ => p.1 • Disk.indicator f (e.symm (polarCoord.symm p)))
      (fun p : ℝ × ℝ => (Ioo (0 : ℝ) 1).indicator (fun r => g r * r) p.1 * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    intro p hp
    rcases hp with ⟨hr0, _⟩
    simp only [mem_Ioi] at hr0
    have hx0 : (e.symm (polarCoord.symm p)) 0 = p.1 * Real.cos p.2 := by
      simp [e, MeasurableEquiv.finTwoArrow, polarCoord]
    have hx1 : (e.symm (polarCoord.symm p)) 1 = p.1 * Real.sin p.2 := by
      simp [e, MeasurableEquiv.finTwoArrow, polarCoord]
    have hsq : (e.symm (polarCoord.symm p)) 0 ^ 2 + (e.symm (polarCoord.symm p)) 1 ^ 2 = p.1 ^ 2 := by
      rw [hx0, hx1]
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hrad : rad2 (e.symm (polarCoord.symm p)) = p.1 := by
      unfold rad2
      rw [hsq, Real.sqrt_sq hr0.le]
    have hmem : e.symm (polarCoord.symm p) ∈ Disk ↔ p.1 ∈ Ioo (0 : ℝ) 1 := by
      change (e.symm (polarCoord.symm p)) 0 ^ 2 + (e.symm (polarCoord.symm p)) 1 ^ 2 < 1 ↔
        0 < p.1 ∧ p.1 < 1
      rw [hsq]
      exact ⟨fun h => ⟨hr0, by nlinarith⟩, fun h => by nlinarith [h.1, h.2]⟩
    by_cases h1 : p.1 ∈ Ioo (0 : ℝ) 1
    · have hD : e.symm (polarCoord.symm p) ∈ Disk := hmem.mpr h1
      have hne : rad2 (e.symm (polarCoord.symm p)) ≠ 0 := by rw [hrad]; exact hr0.ne'
      simp only [indicator_of_mem hD, indicator_of_mem h1, smul_eq_mul, mul_one,
        he _ hD hne, hrad]
      ring
    · have hD : e.symm (polarCoord.symm p) ∉ Disk := fun h => h1 (hmem.mp h)
      simp only [indicator_of_notMem hD, indicator_of_notMem h1, smul_zero, zero_mul]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hpm := integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
    (fun r => (Ioo (0 : ℝ) 1).indicator (fun r => g r * r) r) (fun _ => (1 : ℝ))
  rw [hpm]
  have hθ : (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  have hr : (∫ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun r => g r * r) r) =
      ∫ r in Ioo (0 : ℝ) 1, g r * r := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Ioo (0 : ℝ) 1 ∩ Ioi 0 = Ioo 0 1 :=
      Set.inter_eq_left.mpr fun r hr => hr.1
    rw [hinter]
  rw [hθ, hr]
  ring

private lemma rg_polar_integrable (f : Space2 → ℝ) (g : ℝ → ℝ)
    (he : ∀ x ∈ Disk, rad2 x ≠ 0 → f x = g (rad2 x))
    (hg : IntegrableOn (fun r => g r * r) (Ioo (0 : ℝ) 1)) :
    IntegrableOn f Disk := by
  let e : Space2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have hmp : MeasurePreserving e (volume : Measure Space2) (volume : Measure (ℝ × ℝ)) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_toLp (Fin 2)).symm
  have hDisk_meas : MeasurableSet Disk := by
    have hopen : IsOpen Disk := by
      change IsOpen {x : Space2 | x 0 ^ 2 + x 1 ^ 2 < 1}
      exact isOpen_lt (by fun_prop) continuous_const
    exact hopen.measurableSet
  have hrad_polar : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      rad2 (e.symm (polarCoord.symm p)) = p.1 ∧
      (e.symm (polarCoord.symm p) ∈ Disk ↔ p.1 ∈ Ioo (0 : ℝ) 1) := by
    intro p hp
    rw [polarCoord_target] at hp
    have hr0 : 0 < p.1 := hp.1
    have hx0 : (e.symm (polarCoord.symm p)) 0 = p.1 * Real.cos p.2 := by
      simp [e, MeasurableEquiv.finTwoArrow, polarCoord]
    have hx1 : (e.symm (polarCoord.symm p)) 1 = p.1 * Real.sin p.2 := by
      simp [e, MeasurableEquiv.finTwoArrow, polarCoord]
    have hsq : (e.symm (polarCoord.symm p)) 0 ^ 2 + (e.symm (polarCoord.symm p)) 1 ^ 2 = p.1 ^ 2 := by
      rw [hx0, hx1]
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hrad : rad2 (e.symm (polarCoord.symm p)) = p.1 := by
      unfold rad2
      rw [hsq, Real.sqrt_sq hr0.le]
    refine ⟨hrad, ?_⟩
    change (e.symm (polarCoord.symm p)) 0 ^ 2 + (e.symm (polarCoord.symm p)) 1 ^ 2 < 1 ↔
      0 < p.1 ∧ p.1 < 1
    rw [hsq]
    exact ⟨fun h => ⟨hr0, by nlinarith⟩, fun h => by nlinarith [h.1, h.2]⟩
  have hlint_eq : ∀ (F : Space2 → ℝ≥0∞) (G : ℝ → ℝ≥0∞), Measurable G →
      (∀ x ∈ Disk, rad2 x ≠ 0 → F x = G (rad2 x)) →
      (∫⁻ x in Disk, F x) =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * G r := by
    intro F G hGm hFG
    rw [← lintegral_indicator hDisk_meas]
    have hpush : (∫⁻ x : Space2, Disk.indicator F x) =
        ∫⁻ y : ℝ × ℝ, Disk.indicator F (e.symm y) :=
      (hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding (Disk.indicator F)).symm
    rw [hpush, ← lintegral_comp_polarCoord_symm]
    have hcongr : EqOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • Disk.indicator F (e.symm (polarCoord.symm p)))
        (fun p : ℝ × ℝ => (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r * G r) p.1 * (1 : ℝ≥0∞))
        polarCoord.target := by
      intro p hp
      have ⟨hrad, hmem⟩ := hrad_polar p hp
      rw [polarCoord_target] at hp
      by_cases h1 : p.1 ∈ Ioo (0 : ℝ) 1
      · have hD : e.symm (polarCoord.symm p) ∈ Disk := hmem.mpr h1
        have hne : rad2 (e.symm (polarCoord.symm p)) ≠ 0 := by rw [hrad]; exact hp.1.ne'
        simp only [indicator_of_mem hD, indicator_of_mem h1, smul_eq_mul, mul_one,
          hFG _ hD hne, hrad]
      · have hD : e.symm (polarCoord.symm p) ∉ Disk := fun h => h1 (hmem.mp h)
        simp only [indicator_of_notMem hD, indicator_of_notMem h1, smul_zero, zero_mul]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hprod := lintegral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
      (f := (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r * G r))
      (g := fun _ => (1 : ℝ≥0∞))
      ((ENNReal.measurable_ofReal.mul hGm).indicator measurableSet_Ioo).aemeasurable
      aemeasurable_const
    rw [hprod]
    have hθ : (∫⁻ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) = ENNReal.ofReal (2 * Real.pi) := by
      rw [setLIntegral_const, one_mul, Real.volume_Ioo]
      congr 1; ring
    have hr : (∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r * G r) r) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * G r := by
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
      have hinter : Ioo (0 : ℝ) 1 ∩ Ioi 0 = Ioo 0 1 :=
        Set.inter_eq_left.mpr fun r hr => hr.1
      rw [hinter]
    rw [hθ, hr, mul_comm]
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h1 := hg.aestronglyMeasurable.mul measurable_inv.aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_inv_cancel_right₀ hr.1.ne' (g r)
  let g' : ℝ → ℝ := hg_aesm.mk g
  have hg'_sm : StronglyMeasurable g' := hg_aesm.stronglyMeasurable_mk
  have hg_ae : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g' := hg_aesm.ae_eq_mk
  let s : Set ℝ := {r : ℝ | r ∈ Ioo (0 : ℝ) 1 ∧ g r ≠ g' r}
  have hs0 : volume s = 0 := by
    have h1 : volume.restrict (Ioo (0 : ℝ) 1) {r | g r ≠ g' r} = 0 := ae_iff.mp hg_ae
    rw [Measure.restrict_apply' measurableSet_Ioo] at h1
    have hseq : s = {r | g r ≠ g' r} ∩ Ioo (0 : ℝ) 1 := by
      ext r; simp [s, and_comm]
    rwa [hseq]
  let t : Set ℝ := toMeasurable volume s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable volume s
  have hst : s ⊆ t := subset_toMeasurable volume s
  have ht0 : volume t = 0 := by rw [measure_toMeasurable]; exact hs0
  let N : Set Space2 := Disk ∩ {x : Space2 | rad2 x = 0 ∨ rad2 x ∈ t}
  have hN_meas : MeasurableSet N :=
    hDisk_meas.inter ((isClosed_singleton.preimage rg_rad_continuous).measurableSet.union
      (ht_meas.preimage rg_rad_continuous.measurable))
  have hN0 : volume.restrict Disk N = 0 := by
    have h1 : ∫⁻ x in Disk, N.indicator 1 x =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * t.indicator 1 r := by
      apply hlint_eq _ _ (measurable_const.indicator ht_meas)
      intro x hx hr
      by_cases hxt : rad2 x ∈ t
      · have hxN : x ∈ N := ⟨hx, Or.inr hxt⟩
        simp [indicator_of_mem hxN, indicator_of_mem hxt]
      · have hxN : x ∉ N := fun h => h.2.elim hr hxt
        simp [indicator_of_notMem hxN, indicator_of_notMem hxt]
    have ht_zero : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * t.indicator 1 r) = 0 := by
      have hae : (fun r => ENNReal.ofReal r * t.indicator 1 r) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun _ => (0 : ℝ≥0∞) := by
        have hnt : ∀ᵐ r ∂volume, r ∉ t := by
          rw [ae_iff]; simpa using ht0
        filter_upwards [ae_restrict_of_ae hnt] with r hr
        simp [indicator_of_notMem hr]
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [ht_zero, mul_zero, lintegral_indicator_one hN_meas] at h1
    exact h1
  have hf_ae : f =ᵐ[volume.restrict Disk] fun x => g' (rad2 x) := by
    have hnotN : ∀ᵐ x ∂(volume.restrict Disk), x ∉ N := by
      rw [ae_iff]; simpa using hN0
    filter_upwards [ae_restrict_mem hDisk_meas, hnotN] with x hx hnx
    have hr : rad2 x ≠ 0 := fun h0 => hnx ⟨hx, Or.inl h0⟩
    have hnt : rad2 x ∉ t := fun ht' => hnx ⟨hx, Or.inr ht'⟩
    have hns : rad2 x ∉ s := fun hs' => hnt (hst hs')
    have hm : rad2 x ∈ Ioo (0 : ℝ) 1 := rg_rad_mem hx hr
    have hgeq : g (rad2 x) = g' (rad2 x) := by
      by_contra hne
      exact hns ⟨hm, hne⟩
    rw [he x hx hr, hgeq]
  refine ⟨(hg'_sm.comp_measurable rg_rad_continuous.measurable).aestronglyMeasurable.congr hf_ae.symm, ?_⟩
  change ∫⁻ x in Disk, ‖f x‖ₑ < ⊤
  rw [lintegral_congr_ae (hf_ae.mono fun x hx => by rw [hx])]
  have hfin := hlint_eq (fun x => ‖g' (rad2 x)‖ₑ) (fun r => ‖g' r‖ₑ) hg'_sm.eNorm
    (fun _ _ _ => rfl)
  rw [hfin]
  have hr_eq : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ‖g' r‖ₑ) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ‖g r * r‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_ae] with r hr hgeq
    rw [← hgeq, eNorm_mul, mul_comm, Real.eNorm_eq_ofReal hr.1.le]
  rw [hr_eq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2

private def rgTotal (μ : Measure ℝ) (u : Space2 → ℝ → Space3) : ℝ :=
  Real.sqrt (∫ x in Disk, ∫ z, ‖u x z‖ ^ 2 ∂μ)

private def rgObserved (μ : Measure ℝ) (u : Space2 → ℝ → Space3) : ℝ :=
  Real.sqrt (∫ x in Disk, ∫ z, |radialComp u x z| ^ 2 ∂μ)

private lemma rg_radial_smul (u : Space2 → ℝ → Space3) (c : ℝ) (x : Space2) (z : ℝ) :
    radialComp (fun y s => c • u y s) x z = c * radialComp u x z := by
  unfold radialComp
  split_ifs
  · simp
  · change (x 0 * (c * u x z 0) + x 1 * (c * u x z 1)) / rad2 x =
        c * ((x 0 * u x z 0 + x 1 * u x z 1) / rad2 x)
    ring

private lemma rg_total_smul (μ : Measure ℝ) (u : Space2 → ℝ → Space3)
    {c : ℝ} (hc : 0 ≤ c) :
    rgTotal μ (fun x z => c • u x z) = c * rgTotal μ u := by
  unfold rgTotal
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow,
    integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

private lemma rg_observed_smul (μ : Measure ℝ) (u : Space2 → ℝ → Space3)
    {c : ℝ} (hc : 0 ≤ c) :
    rgObserved μ (fun x z => c • u x z) = c * rgObserved μ u := by
  unfold rgObserved
  simp only [rg_radial_smul, abs_mul, abs_of_nonneg hc, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

private lemma rg_normalize (μ : Measure ℝ) (u : Space2 → ℝ → Space3)
    (E : (Space2 → ℝ → Space3) → Space2 → ℝ → Space3)
    (hE : ∀ c : ℝ, ∀ x z, E (fun y s => c • u y s) x z = c • E u x z)
    {p : ℝ} (hu : 0 < rgTotal μ u)
    (hg : p * rgTotal μ u ≤ rgObserved μ (E u)) :
    let c := (rgTotal μ u)⁻¹
    rgTotal μ (fun x z => c • u x z) = 1 ∧
    p ≤ rgObserved μ (E (fun x z => c • u x z)) := by
  let c := (rgTotal μ u)⁻¹
  have hc : 0 ≤ c := (inv_pos.mpr hu).le
  have he : E (fun x z => c • u x z) = fun x z => c • E u x z :=
    funext fun x => funext fun z => hE c x z
  change rgTotal μ (fun x z => c • u x z) = 1 ∧
    p ≤ rgObserved μ (E (fun x z => c • u x z))
  rw [rg_total_smul μ u hc, he, rg_observed_smul μ (E u) hc]
  constructor
  · exact inv_mul_cancel₀ hu.ne'
  · calc
      p = c * (p * rgTotal μ u) := by
        unfold c
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hc

private def rgSlice (μ : Measure ℝ) (U : ℝ → ℝ → ℝ) (A : ℝ) : Prop :=
  (∀ r ∈ Ioo (0 : ℝ) 1, Integrable (fun z => U r z ^ 2) μ) ∧
  IntegrableOn (fun r => (∫ z, U r z ^ 2 ∂μ) * r) (Ioo (0 : ℝ) 1) ∧
  (∫ r in Ioo (0 : ℝ) 1, (∫ z, U r z ^ 2 ∂μ) * r) = A

private lemma rg_lift_total {μ : Measure ℝ} {U W : ℝ → ℝ → ℝ} {A B : ℝ}
    (hU : rgSlice μ U A) (hW : rgSlice μ W B) :
    rgTotal μ (rgLift U W) = Real.sqrt (2 * Real.pi * (A + B)) := by
  unfold rgTotal
  rw [rg_polar _ (fun r => (∫ z, U r z ^ 2 ∂μ) + (∫ z, W r z ^ 2 ∂μ))]
  · simp only [add_mul]
    rw [integral_add hU.2.1 hW.2.1, hU.2.2, hW.2.2]
  · intro x hx hr
    have hm := rg_rad_mem hx hr
    simp only [rg_lift_norm U W hr]
    exact integral_add (hU.1 _ hm) (hW.1 _ hm)

private lemma rg_observed_formula {μ : Measure ℝ}
    {u : Space2 → ℝ → Space3} {U : ℝ → ℝ → ℝ} {A : ℝ}
    (hU : rgSlice μ U A)
    (he : ∀ x ∈ Disk, ∀ z : ℝ, radialComp u x z =
      if rad2 x = 0 then 0 else U (rad2 x) z) :
    rgObserved μ u = Real.sqrt (2 * Real.pi * A) := by
  unfold rgObserved
  rw [rg_polar _ (fun r => ∫ z, U r z ^ 2 ∂μ)]
  · rw [hU.2.2]
  · intro x hx hr
    simp only [he x hx, hr, ↓reduceIte, sq_abs]

private lemma rg_wave_slice {L k : ℝ} (hL : 0 < L) (hk : k = 2 * Real.pi / L)
    {R : ℝ → ℂ}
    (hi : IntegrableOn (fun r => ‖R r‖ ^ 2 * r) (Ioo (0 : ℝ) 1)) :
    rgSlice (volume.restrict (Ioo (0 : ℝ) L)) (rgWave k R)
      (2 * L * radL2Sq R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r _
    have hc : Continuous (fun z => rgWave k R r z ^ 2) := by
      unfold rgWave
      fun_prop
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · simp only [rg_wave_integral hL hk, mul_assoc]
    exact (hi.const_mul L).const_mul 2
  · simp only [rg_wave_integral hL hk, mul_assoc, radL2Sq, integral_const_mul]

private lemma rg_initial_integrable {R : ℝ → ℂ}
    (hR : IsRadialCore R) (hs : tsupport R ⊆ Icc (1 / 4 : ℝ) (3 / 4)) (k : ℝ) :
    IntegrableOn (fun r => ‖R r‖ ^ 2 * r) (Ioo (0 : ℝ) 1) ∧
    IntegrableOn (fun r => ‖modalZ k R r‖ ^ 2 * r) (Ioo (0 : ℝ) 1) := by
  have h₀ := hR.1.continuous
  have h₁ := (rg_modalZ_smooth hR hs k).continuous
  constructor
  · exact ((h₀.norm.pow 2).mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact ((h₁.norm.pow 2).mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma rg_periodic_total {L k : ℝ} (hL : 0 < L) (hk : k = 2 * Real.pi / L)
    {R : ℝ → ℂ} (hR : IsRadialCore R)
    (hs : tsupport R ⊆ Icc (1 / 4 : ℝ) (3 / 4)) :
    pipePeriodicL2Norm L (realPeriodicMode k R (modalZ k R)) =
      Real.sqrt (4 * Real.pi * L) * modalHk R (modalZ k R) := by
  obtain ⟨h₀, h₁⟩ := rg_initial_integrable hR hs k
  change rgTotal (volume.restrict (Ioo (0 : ℝ) L))
    (realPeriodicMode k R (modalZ k R)) = _
  rw [rg_mode_eq, rg_lift_total (rg_wave_slice hL hk h₀) (rg_wave_slice hL hk h₁)]
  unfold modalHk modalHkSq
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * L)]
  congr 1
  ring

private lemma rg_periodic_observed (P : PipeLinearEvolution)
    {L ν k t : ℝ} (hL : 0 < L) (hν : 0 < ν)
    (hk : k = 2 * Real.pi / L) (ht : 0 ≤ t)
    {R : ℝ → ℂ} (hR : IsRadialCore R) :
    pipePeriodicRadialL2Norm L
        (P.evolPeriodic L ν (realPeriodicMode k R (modalZ k R)) t) =
      Real.sqrt (4 * Real.pi * L) * radL2 (P.solR ν k R t) := by
  have hk₀ : 0 < k := by rw [hk]; positivity
  have hm : ∃ m : ℤ, k = (m : ℝ) * (2 * Real.pi / L) := ⟨1, by simpa using hk⟩
  have he := P.evolPeriodic_mode hL hν hk₀.ne' hm hR t ht
  have hi := (P.sol_slice_integrable hν hk₀.ne' hR t ht).1
  change rgObserved (volume.restrict (Ioo (0 : ℝ) L))
    (P.evolPeriodic L ν (realPeriodicMode k R (modalZ k R)) t) = _
  rw [rg_observed_formula (rg_wave_slice hL hk hi) he]
  unfold radL2
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * L)]
  congr 1
  ring

private lemma rg_ratio {b M q X Y A : ℝ}
    (hb : 0 < b) (hM : 0 < M) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hx : X ≤ M) (hy : b * q ≤ Y) :
    b / M * q * (A * X) ≤ A * Y := by
  calc
    _ = A * (b / M * q * X) := by ring
    _ ≤ A * (b / M * q * M) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hx (by positivity)) hA
    _ = A * (b * q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hy hA

/-- Proof of **Corollary 1.2, periodic pipe** (`\label{gain}`). -/
theorem corollary_1_2_periodic_proof (P : PipeLinearEvolution)
    {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    ∃ c > 0, ∃ ν₀ > 0,
      ∀ ν ∈ Set.Ioo (0 : ℝ) ν₀,
        ∃ u₀ : Space2 → ℝ → Space3,
          IsSmoothPeriodicPipeField L u₀ ∧
          IsAxisymmetricNoSwirl u₀ ∧
          IsNoSlipPipe u₀ ∧
          IsDivFreePipe u₀ ∧
          SupportedOnPeriodicModes (2 * Real.pi / L) u₀ ∧
          pipePeriodicL2Norm L u₀ = 1 ∧
          pipePeriodicRadialL2Norm L (P.evolPeriodic L ν u₀ (a * ν ^ (-(1 / 3 : ℝ)))) ≥
            c * ν ^ (-(1 / 3 : ℝ)) := by
  let k := 2 * Real.pi / L
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨b, hb, M, hM, ν₀, hν₀, hgain⟩ :=
    rg_uniform_gain P.toModalLinearFlow (k₁ := k) ha hk
  refine ⟨b / M, div_pos hb hM, ν₀, hν₀, ?_⟩
  intro ν hν
  let h := ν ^ (1 / 3 : ℝ)
  let q := ν ^ (-(1 / 3 : ℝ))
  let R := oscDataR k a h coreBumpC
  let u := realPeriodicMode k R (modalZ k R)
  let t := a / h
  let μ := volume.restrict (Ioo (0 : ℝ) L)
  have hh : 0 < h := Real.rpow_pos_of_pos hν.1 _
  have hq : 0 < q := Real.rpow_pos_of_pos hν.1 _
  have ht : 0 ≤ t := (div_pos ha hh).le
  have heqt : a * ν ^ (-(1 / 3 : ℝ)) = t := by
    rw [Real.rpow_neg hν.1.le, ← div_eq_mul_inv]
  have hR : IsRadialCore R := oscDataR_isRadialCore hh.ne' coreBumpC_isRadialCore
  have hs : tsupport R ⊆ Icc (1 / 4 : ℝ) (3 / 4) := rg_data_support _ _ _
  obtain ⟨hpos, hupper, hlower⟩ := hgain ν hν k ⟨le_rfl, le_rfl⟩
  have hx : rgTotal μ u = Real.sqrt (4 * Real.pi * L) * modalHk R (modalZ k R) :=
    rg_periodic_total hL (k := k) rfl hR hs
  have hy : rgObserved μ (P.evolPeriodic L ν u t) =
      Real.sqrt (4 * Real.pi * L) * radL2 (P.solR ν k R t) :=
    rg_periodic_observed P hL hν.1 (k := k) rfl ht hR
  have hu : 0 < rgTotal μ u := by
    rw [hx]
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) hpos
  have hg : b / M * q * rgTotal μ u ≤ rgObserved μ (P.evolPeriodic L ν u t) := by
    rw [hx, hy]
    exact rg_ratio hb hM hq.le (Real.sqrt_nonneg _) hupper hlower
  let c := (rgTotal μ u)⁻¹
  have hn := rg_normalize μ u (fun v => P.evolPeriodic L ν v t)
    (fun d x z => P.evolPeriodic_smul L ν d u t x z) hu hg
  have hp : IsSmoothInfinitePipeField (fun x z => c • u x z) ∧
      IsAxisymmetricNoSwirl (fun x z => c • u x z) ∧
      IsNoSlipPipe (fun x z => c • u x z) ∧
      IsDivFreePipe (fun x z => c • u x z) := by
    unfold u
    rw [rg_mode_eq]
    exact rg_lift_properties (rg_wave_compatible hR hs hk.ne') c
  have hm : SupportedOnPeriodicModes (2 * Real.pi / L) (fun x z => c • u x z) :=
    rg_supported_mode k R (modalZ k R) c
  refine ⟨fun x z => c • u x z,
    ⟨hp.1, rg_periodic_of_supported hL hm⟩,
    hp.2.1, hp.2.2.1, hp.2.2.2, hm, hn.1, ?_⟩
  rw [heqt]
  exact hn.2

private lemma rg_envelope {k₀ k₁ : ℝ} (hk : k₀ < k₁) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ioo k₀ k₁ ∧
      ∃ p ∈ Ioo k₀ k₁, φ p ≠ 0 := by
  let p := (k₀ + k₁) / 2
  let B : ContDiffBump p :=
    { rIn := (k₁ - k₀) / 8
      rOut := (k₁ - k₀) / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨B, B.contDiff, B.hasCompactSupport, ?_, p, ?_, ?_⟩
  · rw [B.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -( (k₁ - k₀) / 4) ≤ x - p ∧ x - p ≤ (k₁ - k₀) / 4 at hx
    unfold p at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · unfold p
    exact ⟨by linarith, by linarith⟩
  · rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)]
    exact one_ne_zero

private lemma rg_joint_deriv {R : ℝ → ℝ → ℂ}
    (hR : ContDiff ℝ ∞ (Function.uncurry R)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (R p.1) p.2) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry R)) :=
    contDiffOn_univ.mp
      (hR.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
  have he : (fun p : ℝ × ℝ => deriv (R p.1) p.2) =
      fun p => fderiv ℝ (Function.uncurry R) p ((0, 1) : ℝ × ℝ) := by
    funext p
    have hp : HasDerivAt (fun s : ℝ => (p.1, s)) ((0, 1) : ℝ × ℝ) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact ((hR.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
      p.2 hp).deriv
  rw [he]
  fun_prop

private lemma rg_packet_eq_interval {k₀ k₁ : ℝ} (hk : k₀ < k₁)
    {φ : ℝ → ℝ} (hs : tsupport φ ⊆ Ioo k₀ k₁) (Q : ℝ → ℝ → ℂ) (r z : ℝ) :
    rgPacket φ Q r z =
      Real.sqrt (2 / Real.pi) *
        (∫ k in k₀..k₁, Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) *
          ((φ k : ℂ) * Q k r)).re := by
  unfold rgPacket
  congr 2
  rw [intervalIntegral.integral_of_le hk.le]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro k hk'
  have h0 : φ k = 0 := by
    by_contra hne
    have hm := hs (subset_tsupport φ hne)
    exact hk' ⟨hm.1, hm.2.le⟩
  simp [h0]

private lemma rg_packet_compatible {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < k₁)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (_hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo k₀ k₁)
    {R : ℝ → ℝ → ℂ} (hR : ContDiff ℝ ∞ (Function.uncurry R))
    (hRs : ∀ k : ℝ, tsupport (R k) ⊆ Icc (1 / 4 : ℝ) (3 / 4)) :
    rgCompatible (rgPacket φ R) (rgPacket φ (fun k => modalZ k (R k))) := by
  let Z := fun k => modalZ k (R k)
  let FR : (ℝ × ℝ) × ℝ → ℂ := fun q =>
    Complex.exp (Complex.I * ((q.2 * q.1.2 : ℝ) : ℂ)) * ((φ q.2 : ℂ) * R q.2 q.1.1)
  let FZ : (ℝ × ℝ) × ℝ → ℂ := fun q =>
    Complex.exp (Complex.I * ((q.2 * q.1.2 : ℝ) : ℂ)) * ((φ q.2 : ℂ) * Z q.2 q.1.1)
  have hφc : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => (φ q.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hφ.comp contDiff_snd)
  have hexp : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      Complex.exp (Complex.I * ((q.2 * q.1.2 : ℝ) : ℂ))) := by
    have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => ((q.2 * q.1.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
    exact (contDiff_const.mul h1).cexp
  have hFR : ContDiff ℝ ∞ FR := by
    have hR' : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => R q.2 q.1.1) :=
      hR.comp (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst))
    exact hexp.mul (hφc.mul hR')
  have hφZ : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => (φ q.2 : ℂ) * Z q.2 q.1.1) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hkq : q.2 ∈ tsupport φ
    · by_cases hrq : q.1.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)
      · have hkpos : 0 < q.2 := hk₀.trans (hs hkq).1
        have hrpos : 0 < q.1.1 := by linarith [hrq.1]
        have hkc : Complex.I * (q.2 : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hkpos.ne')
        have hrc : (q.1.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
        have hdR : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (R p.2) p.1.1) :=
          (rg_joint_deriv hR).comp (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst))
        have hR' : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => R p.2 p.1.1) :=
          hR.comp (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst))
        have hrcf : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (p.1.1 : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
        have hkcf : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => Complex.I * (p.2 : ℂ)) :=
          contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
        have hZat : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => Z p.2 p.1.1) q := by
          change ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
            -(deriv (R p.2) p.1.1 + R p.2 p.1.1 * (p.1.1 : ℂ)⁻¹) * (Complex.I * (p.2 : ℂ))⁻¹) q
          exact ((hdR.contDiffAt.add (hR'.contDiffAt.mul (hrcf.contDiffAt.inv hrc))).neg).mul
            (hkcf.contDiffAt.inv hkc)
        exact hφc.contDiffAt.mul hZat
      · have he : (fun p : (ℝ × ℝ) × ℝ => (φ p.2 : ℂ) * Z p.2 p.1.1) =ᶠ[𝓝 q] fun _ => 0 := by
          have ho : IsOpen {p : (ℝ × ℝ) × ℝ | p.1.1 ∉ Icc (1 / 4 : ℝ) (3 / 4)} :=
            isClosed_Icc.isOpen_compl.preimage (continuous_fst.comp continuous_fst)
          filter_upwards [ho.mem_nhds hrq] with p hp
          simp [Z, (rg_modalZ_zero (hRs p.2) p.2 hp).2]
        exact contDiffAt_const.congr_of_eventuallyEq he
    · have he : (fun p : (ℝ × ℝ) × ℝ => (φ p.2 : ℂ) * Z p.2 p.1.1) =ᶠ[𝓝 q] fun _ => 0 := by
        have ho : IsOpen {p : (ℝ × ℝ) × ℝ | p.2 ∉ tsupport φ} :=
          (isClosed_tsupport φ).isOpen_compl.preimage continuous_snd
        filter_upwards [ho.mem_nhds hkq] with p hp
        have h0 : φ p.2 = 0 := by
          by_contra hne
          exact hp (subset_tsupport φ hne)
        simp [h0]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hFZ : ContDiff ℝ ∞ FZ := hexp.mul hφZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : Function.uncurry (rgPacket φ R) =
        fun p : ℝ × ℝ => Real.sqrt (2 / Real.pi) * (∫ k in k₀..k₁, FR (p, k)).re := by
      funext p; exact rg_packet_eq_interval hk hs R p.1 p.2
    rw [he]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hFR.parametric_intervalIntegral))
  · have he : Function.uncurry (rgPacket φ Z) =
        fun p : ℝ × ℝ => Real.sqrt (2 / Real.pi) * (∫ k in k₀..k₁, FZ (p, k)).re := by
      funext p; exact rg_packet_eq_interval hk hs Z p.1 p.2
    rw [he]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hFZ.parametric_intervalIntegral))
  · intro r hr z
    constructor
    · unfold rgPacket
      have h0 : (fun k : ℝ => Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * ((φ k : ℂ) * R k r)) =
          fun _ => 0 := by
        funext k; simp [(rg_modalZ_zero (hRs k) k hr).1]
      rw [h0]; simp
    · unfold rgPacket
      have h0 : (fun k : ℝ => Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * ((φ k : ℂ) * Z k r)) =
          fun _ => 0 := by
        funext k; simp [Z, (rg_modalZ_zero (hRs k) k hr).2]
      rw [h0]; simp
  · intro r hr z
    -- Differentiate under the interval integral in r and z
    have hFR_r_inf : ContDiff ℝ ∞ (Function.uncurry (fun s k => FR ((s, z), k))) :=
      hFR.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    have hFZ_z_inf : ContDiff ℝ ∞ (Function.uncurry (fun t k => FZ ((r, t), k))) :=
      hFZ.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
    have hFR_r : ContDiff ℝ 1 (Function.uncurry (fun s k => FR ((s, z), k))) :=
      hFR_r_inf.of_le (by simp)
    have hFZ_z : ContDiff ℝ 1 (Function.uncurry (fun t k => FZ ((r, t), k))) :=
      hFZ_z_inf.of_le (by simp)
    have hdf_r := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (a := k₀) (b := k₁) (x₀ := r) (u := univ) univ_mem hFR_r.contDiffOn
    have hdf_z := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (a := k₀) (b := k₁) (x₀ := z) (u := univ) univ_mem hFZ_z.contDiffOn
    have hIntR_cont : Continuous (fun k => fderiv ℝ (fun s => FR ((s, z), k)) r) := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry (fun s k => FR ((s, z), k)))) univ :=
        hFR_r_inf.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)
      have heq : (fun p : ℝ × ℝ => fderiv ℝ (fun s => FR ((s, z), p.2)) p.1) =
          fun p : ℝ × ℝ => (fderiv ℝ (Function.uncurry (fun s k => FR ((s, z), k))) p).comp
            (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
        funext p
        have hd1 := ((hFR_r_inf.differentiable (by simp) p).hasFDerivAt).comp p.1
          ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
        exact hd1.fderiv
      have hcont : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun s => FR ((s, z), p.2)) p.1) := by
        rw [heq]
        exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℂ).flip
          (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp (contDiffOn_univ.mp hfd).continuous
      exact hcont.comp (continuous_const.prodMk continuous_id)
    have hIntZ_cont : Continuous (fun k => fderiv ℝ (fun t => FZ ((r, t), k)) z) := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry (fun t k => FZ ((r, t), k)))) univ :=
        hFZ_z_inf.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)
      have heq : (fun p : ℝ × ℝ => fderiv ℝ (fun t => FZ ((r, t), p.2)) p.1) =
          fun p : ℝ × ℝ => (fderiv ℝ (Function.uncurry (fun t k => FZ ((r, t), k))) p).comp
            (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
        funext p
        have hd1 := ((hFZ_z_inf.differentiable (by simp) p).hasFDerivAt).comp p.1
          ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
        exact hd1.fderiv
      have hcont : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun t => FZ ((r, t), p.2)) p.1) := by
        rw [heq]
        exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℂ).flip
          (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp (contDiffOn_univ.mp hfd).continuous
      exact hcont.comp (continuous_const.prodMk continuous_id)
    have hd_r : HasDerivAt (fun s => ∫ k in k₀..k₁, FR ((s, z), k))
        (∫ k in k₀..k₁, deriv (fun s => FR ((s, z), k)) r) r := by
      have h1 := hdf_r.hasDerivAt
      have h2 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).intervalIntegral_comp_comm
        (hIntR_cont.intervalIntegrable (μ := volume) k₀ k₁)
      simp only [ContinuousLinearMap.apply_apply] at h2
      have h3 : (∫ k in k₀..k₁, fderiv ℝ (fun s => FR ((s, z), k)) r 1) =
          ∫ k in k₀..k₁, deriv (fun s => FR ((s, z), k)) r := rfl
      rw [h3] at h2
      exact h2 ▸ h1
    have hd_z : HasDerivAt (fun t => ∫ k in k₀..k₁, FZ ((r, t), k))
        (∫ k in k₀..k₁, deriv (fun t => FZ ((r, t), k)) z) z := by
      have h1 := hdf_z.hasDerivAt
      have h2 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).intervalIntegral_comp_comm
        (hIntZ_cont.intervalIntegrable (μ := volume) k₀ k₁)
      simp only [ContinuousLinearMap.apply_apply] at h2
      have h3 : (∫ k in k₀..k₁, fderiv ℝ (fun t => FZ ((r, t), k)) z 1) =
          ∫ k in k₀..k₁, deriv (fun t => FZ ((r, t), k)) z := rfl
      rw [h3] at h2
      exact h2 ▸ h1
    have hderiv_R : deriv (fun s => rgPacket φ R s z) r =
        Real.sqrt (2 / Real.pi) * (∫ k in k₀..k₁, deriv (fun s => FR ((s, z), k)) r).re := by
      have he : (fun s => rgPacket φ R s z) =
          fun s => Real.sqrt (2 / Real.pi) * (∫ k in k₀..k₁, FR ((s, z), k)).re := by
        funext s; exact rg_packet_eq_interval hk hs R s z
      rw [he]
      exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd_r).const_mul _).deriv
    have hderiv_Z : deriv (rgPacket φ Z r) z =
        Real.sqrt (2 / Real.pi) * (∫ k in k₀..k₁, deriv (fun t => FZ ((r, t), k)) z).re := by
      have he : rgPacket φ Z r =
          fun t => Real.sqrt (2 / Real.pi) * (∫ k in k₀..k₁, FZ ((r, t), k)).re := by
        funext t; exact rg_packet_eq_interval hk hs Z r t
      rw [he]
      exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hd_z).const_mul _).deriv
    rw [hderiv_R, hderiv_Z, rg_packet_eq_interval hk hs R r z]
    have hpt (k : ℝ) : deriv (fun s => FR ((s, z), k)) r + FR ((r, z), k) / (r : ℂ) +
        deriv (fun t => FZ ((r, t), k)) z = 0 := by
      by_cases hkm : k ∈ tsupport φ
      · have hkpos : 0 < k := hk₀.trans (hs hkm).1
        have hkc : Complex.I * (k : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hkpos.ne')
        have hRk : ContDiff ℝ ∞ (R k) := hR.comp (contDiff_const.prodMk contDiff_id)
        have hdr : deriv (fun s => FR ((s, z), k)) r =
            Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * ((φ k : ℂ) * deriv (R k) r) := by
          have hd1 := ((hRk.differentiable (by simp) r).hasDerivAt.const_mul (φ k : ℂ)).const_mul
            (Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)))
          exact hd1.deriv
        have hdz : deriv (fun t => FZ ((r, t), k)) z =
            Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) *
              ((φ k : ℂ) * Z k r) := by
          have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((k * t : ℝ) : ℂ))
              (Complex.I * (k : ℂ)) z := by
            have h0 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z
              ((hasDerivAt_id' z).const_mul k)).const_mul Complex.I
            simpa using h0
          have h2 : HasDerivAt (fun t => FZ ((r, t), k))
              (Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) *
                ((φ k : ℂ) * Z k r)) z := by
            convert (h1.cexp.mul_const ((φ k : ℂ) * Z k r)) using 1
            ring
          exact h2.deriv
        rw [hdr, hdz]
        dsimp only [FR, Z, modalZ]
        field_simp [hkc]
        ring
      · have h0 : φ k = 0 := by
          by_contra hne; exact hkm (subset_tsupport φ hne)
        have hfr0 : (fun s => FR ((s, z), k)) = fun _ => 0 := by funext s; simp [FR, h0]
        have hfz0 : (fun t => FZ ((r, t), k)) = fun _ => 0 := by funext t; simp [FZ, h0]
        rw [hfr0, hfz0]
        simp [FR, h0]
    have hi1 : IntervalIntegrable (fun k => deriv (fun s => FR ((s, z), k)) r) volume k₀ k₁ := by
      have hc : Continuous (fun k => deriv (fun s => FR ((s, z), k)) r) :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.comp hIntR_cont
      exact hc.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun k => FR ((r, z), k) / (r : ℂ)) volume k₀ k₁ :=
      ((hFR.continuous.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)).div_const
        _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun k => deriv (fun t => FZ ((r, t), k)) z) volume k₀ k₁ := by
      have hc : Continuous (fun k => deriv (fun t => FZ ((r, t), k)) z) :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.comp hIntZ_cont
      exact hc.intervalIntegrable _ _
    have hsum : (∫ k in k₀..k₁, deriv (fun s => FR ((s, z), k)) r) +
        (∫ k in k₀..k₁, FR ((r, z), k)) / (r : ℂ) +
        (∫ k in k₀..k₁, deriv (fun t => FZ ((r, t), k)) z) = 0 := by
      have hdiv : (∫ k in k₀..k₁, FR ((r, z), k)) / (r : ℂ) =
          ∫ k in k₀..k₁, FR ((r, z), k) / (r : ℂ) := by
        simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
      rw [hdiv, ← intervalIntegral.integral_add hi1 hi2,
        ← intervalIntegral.integral_add (hi1.add hi2) hi3]
      simp_rw [hpt]
      simp
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.div_ofReal_re, Complex.zero_re] at hre
    have : Real.sqrt (2 / Real.pi) * (∫ k in k₀..k₁, deriv (fun s => FR ((s, z), k)) r).re +
        Real.sqrt (2 / Real.pi) * (∫ k in k₀..k₁, FR ((r, z), k)).re / r +
        Real.sqrt (2 / Real.pi) * (∫ k in k₀..k₁, deriv (fun t => FZ ((r, t), k)) z).re =
        Real.sqrt (2 / Real.pi) * ((∫ k in k₀..k₁, deriv (fun s => FR ((s, z), k)) r).re +
        (∫ k in k₀..k₁, FR ((r, z), k)).re / r +
        (∫ k in k₀..k₁, deriv (fun t => FZ ((r, t), k)) z).re) := by ring
    rw [this, hre, mul_zero]

private lemma rg_spectrum {k₀ k₁ : ℝ} (hk₀ : 0 < k₀)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hs : tsupport φ ⊆ Ioo k₀ k₁)
    {R : ℝ → ℝ → ℂ} {r : ℝ} (hR : ContinuousOn (fun k => R k r) (Icc k₀ k₁)) :
    ∃ g : ℝ → ℂ, Continuous g ∧ HasCompactSupport g ∧
      (∀ k, |k| ∉ Icc k₀ k₁ → g k = 0) ∧
      (∀ z, axialInvFourier g z = (rgPacket φ R r z : ℂ)) ∧
      (∫ k : ℝ, ‖g k‖ ^ 2) =
        2 * ∫ k in Icc k₀ k₁, φ k ^ 2 * ‖R k r‖ ^ 2 := by
  let f := fun k : ℝ => (φ k : ℂ) * R k r
  let g := fun k : ℝ => f k + starRingEnd ℂ (f (-k))
  have hf₀ (k : ℝ) (hk : k ∉ tsupport φ) : f k = 0 := by
    have he : φ k = 0 := by
      by_contra hn
      exact hk (subset_tsupport φ hn)
    simp [f, he]
  have hfmem (k : ℝ) (hk : f k ≠ 0) : k ∈ Ioo k₀ k₁ := by
    apply hs
    by_contra hn
    exact hk (hf₀ k hn)
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro k
    by_cases hm : k ∈ tsupport φ
    · have hkm := hs hm
      have hrk := hR.continuousAt (Icc_mem_nhds hkm.1 hkm.2)
      exact (Complex.continuous_ofReal.continuousAt.comp
        hφ.continuousAt).mul hrk
    · have he : f =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hm] with y hy
        exact hf₀ y hy
      exact continuousAt_const.congr_of_eventuallyEq he
  have hfn (k : ℝ) (hk : |k| ∉ Icc k₀ k₁) : f k = 0 := by
    by_contra hn
    have hm := hfmem k hn
    apply hk
    rw [abs_of_pos (hk₀.trans hm.1)]
    exact ⟨hm.1.le, hm.2.le⟩
  have hgn (k : ℝ) (hk : |k| ∉ Icc k₀ k₁) : g k = 0 := by
    have hk' : |-k| ∉ Icc k₀ k₁ := by simpa using hk
    simp [g, hfn k hk, hfn (-k) hk']
  have hcompact {u : ℝ → ℂ} (hu : ∀ k, |k| ∉ Icc k₀ k₁ → u k = 0) :
      HasCompactSupport u := by
    apply (isCompact_Icc (a := -k₁) (b := k₁)).of_isClosed_subset
      (isClosed_tsupport u)
    apply closure_minimal _ isClosed_Icc
    intro k hk
    have hm : |k| ∈ Icc k₀ k₁ := by
      by_contra hn
      exact hk (hu k hn)
    exact abs_le.mp hm.2
  have hg : Continuous g := by
    exact hf.add (hf.comp continuous_neg).star
  have hfc := hcompact hfn
  refine ⟨g, hg, hcompact hgn, hgn, ?_, ?_⟩
  · intro z
    let e := fun k : ℝ => Complex.exp (Complex.I * ((k * z : ℝ) : ℂ))
    let u := fun k => e k * f k
    let v := fun k => e k * starRingEnd ℂ (f (-k))
    have he : Continuous e := by unfold e; fun_prop
    have huc : HasCompactSupport u := by
      apply hcompact
      intro k hk
      simp [u, hfn k hk]
    have hvc : HasCompactSupport v := by
      apply hcompact
      intro k hk
      have hk' : |-k| ∉ Icc k₀ k₁ := by simpa using hk
      simp [v, hfn (-k) hk']
    have hui : Integrable u := (he.mul hf).integrable_of_hasCompactSupport huc
    have hvi : Integrable v :=
      (he.mul (hf.comp continuous_neg).star).integrable_of_hasCompactSupport hvc
    have hev : (∫ k, v k) = starRingEnd ℂ (∫ k, u k) := by
      calc
        _ = ∫ k : ℝ, starRingEnd ℂ (u (-k)) := by
          apply integral_congr_ae
          filter_upwards with k
          simp only [u, v, e, map_mul, ← Complex.exp_conj, Complex.conj_I,
            map_neg, Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_mul]
          congr 2
          ring
        _ = ∫ k : ℝ, starRingEnd ℂ (u k) :=
          integral_neg_eq_self (fun k => starRingEnd ℂ (u k)) volume
        _ = _ := by rw [integral_conj]
    have hsum : (fun k => e k * g k) = fun k => u k + v k := by
      funext k
      exact mul_add _ _ _
    have hsqrt : Real.sqrt (2 / Real.pi) =
        2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
      calc
        _ = Real.sqrt (2 ^ 2 / (2 * Real.pi)) := by
          congr 1
          ring
        _ = _ := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by norm_num),
            div_eq_mul_inv]
    change ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ k, e k * g k) =
      ((Real.sqrt (2 / Real.pi) * (∫ k, u k).re : ℝ) : ℂ)
    rw [hsum, integral_add hui hvi, hev, Complex.add_conj, hsqrt]
    push_cast
    ring
  · have hd (k : ℝ) : ‖g k‖ ^ 2 = ‖f k‖ ^ 2 + ‖f (-k)‖ ^ 2 := by
      by_cases hn : f k = 0
      · simp [g, hn]
      have hm := hfmem k hn
      have hn' : f (-k) = 0 := by
        by_contra hne
        have hm' := hfmem (-k) hne
        linarith [hm.1, hm'.1]
      simp [g, hn']
    have hi : Integrable (fun k => ‖f k‖ ^ 2) := by
      apply (hf.norm.pow 2).integrable_of_hasCompactSupport
      apply (isCompact_Icc (a := -k₁) (b := k₁)).of_isClosed_subset
        (isClosed_tsupport _)
      apply closure_minimal _ isClosed_Icc
      intro k hk
      have hm : |k| ∈ Icc k₀ k₁ := by
        by_contra hn
        apply hk
        simp [hfn k hn]
      exact abs_le.mp hm.2
    have hi' : Integrable (fun k => ‖f (-k)‖ ^ 2) := by
      apply ((hf.comp continuous_neg).norm.pow 2).integrable_of_hasCompactSupport
      apply (isCompact_Icc (a := -k₁) (b := k₁)).of_isClosed_subset
        (isClosed_tsupport _)
      apply closure_minimal _ isClosed_Icc
      intro k hk
      have hm : |-k| ∈ Icc k₀ k₁ := by
        by_contra hn
        apply hk
        simp [hfn (-k) hn]
      rw [abs_neg] at hm
      exact abs_le.mp hm.2
    have hfint : (∫ k, ‖f k‖ ^ 2) =
        ∫ k in Icc k₀ k₁, φ k ^ 2 * ‖R k r‖ ^ 2 := by
      calc
        _ = ∫ k in Icc k₀ k₁, ‖f k‖ ^ 2 := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro k hk
          have hn : f k = 0 := by
            by_contra hne
            have hm := hfmem k hne
            exact hk ⟨hm.1.le, hm.2.le⟩
          simp [hn]
        _ = _ := by
          simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs]
    simp_rw [hd]
    rw [integral_add hi hi', integral_neg_eq_self (fun k => ‖f k‖ ^ 2), hfint]
    ring

private lemma rg_axial_rescale (g : ℝ → ℂ) (z : ℝ) :
    axialInvFourier g z =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        𝓕 g ((-(2 * Real.pi))⁻¹ * z) := by
  rw [axialInvFourier, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  rw [smul_eq_mul]
  congr 2
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

private lemma rg_axial_inv_integrable {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    Integrable (axialInvFourier g) := by
  let ψ : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hg
  have hψ : (ψ : ℝ → ℂ) = g := rfl
  have hi₂ : Integrable (𝓕 g) := by
    have h := (𝓕 ψ).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe, hψ] at h
  have ha : (-(2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (neg_ne_zero.mpr (by positivity))
  have hcomp : Integrable (fun z : ℝ => 𝓕 g ((-(2 * Real.pi))⁻¹ * z)) :=
    hi₂.comp_mul_left' ha
  have heq : axialInvFourier g =
      fun z : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 𝓕 g ((-(2 * Real.pi))⁻¹ * z) := by
    funext z; exact rg_axial_rescale g z
  rw [heq]
  exact hcomp.const_mul _

private lemma rg_axial_off {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {k : ℝ} (hk : g k = 0) :
    axialFourier (axialInvFourier g) k = 0 := by
  let ψ : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hg
  have hψ : (ψ : ℝ → ℂ) = g := rfl
  have hi₁ : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have hi₂ : Integrable (𝓕 g) := by
    have h := (𝓕 ψ).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe, hψ] at h
  have hinv : 𝓕⁻ (𝓕 g) k = g k := hi₁.fourierInv_fourier_eq hi₂ hg.continuous.continuousAt
  have hp : 0 < 2 * Real.pi := by positivity
  let a : ℝ := (-(2 * Real.pi))⁻¹
  unfold axialFourier
  simp_rw [rg_axial_rescale]
  have hconst : (∫ z : ℝ, Complex.exp (-(Complex.I * ((k * z : ℝ) : ℂ))) *
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 𝓕 g (a * z))) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ z : ℝ, Complex.exp (-(Complex.I * ((k * z : ℝ) : ℂ))) * 𝓕 g (a * z) := by
    rw [← integral_const_mul]
    congr 1; ext z; ring
  rw [hconst]
  have hsub : (∫ z : ℝ, Complex.exp (-(Complex.I * ((k * z : ℝ) : ℂ))) * 𝓕 g (a * z)) =
      ((2 * Real.pi : ℝ) : ℂ) * 𝓕⁻ (𝓕 g) k := by
    have h1 := Measure.integral_comp_mul_left
      (fun y : ℝ => Complex.exp (((2 * Real.pi * (y * k) : ℝ) : ℂ) * Complex.I) * 𝓕 g y) a
    have hfun : (fun z : ℝ => Complex.exp (-(Complex.I * ((k * z : ℝ) : ℂ))) * 𝓕 g (a * z)) =
        fun z : ℝ => Complex.exp (((2 * Real.pi * (a * z * k) : ℝ) : ℂ) * Complex.I) * 𝓕 g (a * z) := by
      funext z
      congr 2
      have harg : 2 * Real.pi * (a * z * k) = -(k * z) := by
        unfold a; field_simp
      rw [harg]; push_cast; ring
    rw [hfun, h1]
    have hinv_eq : 𝓕⁻ (𝓕 g) k =
        ∫ y : ℝ, Complex.exp (((2 * Real.pi * (y * k) : ℝ) : ℂ) * Complex.I) * 𝓕 g y := by
      rw [Real.fourierInv_eq]
      apply integral_congr_ae
      filter_upwards with y
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2
      simp only [inner, RCLike.re_to_real, star_trivial, mul_comm, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hinv_eq]
    simp only [a, abs_neg, inv_inv, abs_of_pos hp, Complex.real_smul]
  rw [hsub, hinv, hk, mul_zero, mul_zero, mul_zero]

private lemma rg_packet_supported {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (_hk : k₀ < k₁)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (_hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo k₀ k₁)
    {R : ℝ → ℝ → ℂ} (hR : ContDiff ℝ ∞ (Function.uncurry R))
    (hRs : ∀ k : ℝ, tsupport (R k) ⊆ Icc (1 / 4 : ℝ) (3 / 4)) :
    SupportedInFreqBand k₀ k₁ (realBandPacket φ R (fun k => modalZ k (R k))) ∧
    ∀ x ∈ Disk, ∀ j : Fin 3,
      Integrable (fun z : ℝ => (realBandPacket φ R (fun k => modalZ k (R k)) x z j : ℂ)) := by
  rw [rg_packet_eq]
  have hband_both : ∀ (x : Space2) (Q : ℝ → ℝ → ℂ)
      (hQ : ContDiff ℝ ∞ (fun l => (φ l : ℂ) * Q l (rad2 x))) (d : ℝ),
      (∀ k : ℝ, |k| ∉ Icc k₀ k₁ →
        axialFourier (fun z => ((rgPacket φ Q (rad2 x) z * d : ℝ) : ℂ)) k = 0) ∧
      Integrable (fun z : ℝ => ((rgPacket φ Q (rad2 x) z * d : ℝ) : ℂ)) := by
    intro x Q hQ d
    let r := rad2 x
    let f := fun l : ℝ => (φ l : ℂ) * Q l r
    let g := fun l : ℝ => f l + starRingEnd ℂ (f (-l))
    have hfn : ∀ l, |l| ∉ Icc k₀ k₁ → f l = 0 := by
      intro l hl
      have h0 : φ l = 0 := by
        by_contra hne
        have hm := hs (subset_tsupport φ hne)
        apply hl
        rw [abs_of_pos (hk₀.trans hm.1)]
        exact ⟨hm.1.le, hm.2.le⟩
      simp [f, h0]
    have hgn : ∀ l, |l| ∉ Icc k₀ k₁ → g l = 0 := by
      intro l hl
      have hl' : |-l| ∉ Icc k₀ k₁ := by simpa using hl
      simp [g, hfn l hl, hfn (-l) hl']
    have hgc : HasCompactSupport g := by
      apply (isCompact_Icc (a := -k₁) (b := k₁)).of_isClosed_subset (isClosed_tsupport g)
      apply closure_minimal _ isClosed_Icc
      intro l hl
      have hm : |l| ∈ Icc k₀ k₁ := by
        by_contra hn; exact hl (hgn l hn)
      exact abs_le.mp hm.2
    have hg : ContDiff ℝ ∞ g :=
      hQ.add (Complex.conjCLE.contDiff.comp (hQ.comp contDiff_neg))
    have hinv_eq : ∀ z, axialInvFourier g z = (rgPacket φ Q r z : ℂ) := by
      intro z
      let e := fun l : ℝ => Complex.exp (Complex.I * ((l * z : ℝ) : ℂ))
      let u := fun l => e l * f l
      let v := fun l => e l * starRingEnd ℂ (f (-l))
      have hfc : HasCompactSupport f := by
        apply (isCompact_Icc (a := -k₁) (b := k₁)).of_isClosed_subset (isClosed_tsupport f)
        apply closure_minimal _ isClosed_Icc
        intro l hl
        have hm : |l| ∈ Icc k₀ k₁ := by by_contra hn; exact hl (hfn l hn)
        exact abs_le.mp hm.2
      have huc : HasCompactSupport u := hfc.mul_left
      have hvc : HasCompactSupport v :=
        ((hfc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero (starRingEnd ℂ))).mul_left
      have he_c : Continuous e := by unfold e; fun_prop
      have hui : Integrable u := (he_c.mul hQ.continuous).integrable_of_hasCompactSupport huc
      have hvi : Integrable v :=
        (he_c.mul (hQ.continuous.comp continuous_neg).star).integrable_of_hasCompactSupport hvc
      have hev : (∫ l, v l) = starRingEnd ℂ (∫ l, u l) := by
        calc
          _ = ∫ l : ℝ, starRingEnd ℂ (u (-l)) := by
            apply integral_congr_ae
            filter_upwards with l
            simp only [u, v, e, map_mul, ← Complex.exp_conj, Complex.conj_I,
              map_neg, Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_mul]
            congr 2; ring
          _ = ∫ l : ℝ, starRingEnd ℂ (u l) :=
            integral_neg_eq_self (fun l => starRingEnd ℂ (u l)) volume
          _ = _ := by rw [integral_conj]
      have hsum : (fun l => e l * g l) = fun l => u l + v l := by
        funext l; exact mul_add _ _ _
      have hsqrt : Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
        calc _ = Real.sqrt (2 ^ 2 / (2 * Real.pi)) := by congr 1; ring
          _ = _ := by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by norm_num), div_eq_mul_inv]
      change ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ l, e l * g l) =
        ((Real.sqrt (2 / Real.pi) * (∫ l, u l).re : ℝ) : ℂ)
      rw [hsum, integral_add hui hvi, hev, Complex.add_conj, hsqrt]
      push_cast; ring
    have heq : (fun z => ((rgPacket φ Q r z * d : ℝ) : ℂ)) =
        fun z => axialInvFourier g z * (d : ℂ) := by
      funext z; rw [hinv_eq, Complex.ofReal_mul]
    constructor
    · intro k hkm
      have hz := rg_axial_off hg hgc (hgn k hkm)
      rw [heq]
      unfold axialFourier at hz ⊢
      simp_rw [← mul_assoc]
      rw [integral_mul_const, ← mul_assoc, hz, zero_mul]
    · rw [heq]
      exact (rg_axial_inv_integrable hg hgc).mul_const (d : ℂ)
  have hreg : ∀ x : Space2,
      ContDiff ℝ ∞ (fun l => (φ l : ℂ) * R l (rad2 x)) ∧
      ContDiff ℝ ∞ (fun l => (φ l : ℂ) * modalZ l (R l) (rad2 x)) := by
    intro x
    let r := rad2 x
    let Z := fun l => modalZ l (R l)
    have hRr : ContDiff ℝ ∞ (fun l => R l r) :=
      hR.comp (contDiff_id.prodMk contDiff_const)
    have hdr : ContDiff ℝ ∞ (fun l => deriv (R l) r) :=
      (rg_joint_deriv hR).comp (contDiff_id.prodMk contDiff_const)
    refine ⟨(Complex.ofRealCLM.contDiff.comp hφ).mul hRr, ?_⟩
    by_cases hr : r ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · rw [contDiff_iff_contDiffAt]
      intro l
      by_cases hl : l ∈ tsupport φ
      · have hlpos : 0 < l := hk₀.trans (hs hl).1
        have hlc : Complex.I * (l : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlpos.ne')
        have hZat : ContDiffAt ℝ ∞ (fun s => Z s r) l := by
          change ContDiffAt ℝ ∞ (fun s =>
            -(deriv (R s) r + R s r / (r : ℂ)) * (Complex.I * (s : ℂ))⁻¹) l
          exact ((hdr.contDiffAt.add (hRr.contDiffAt.div_const _)).neg).mul
            (((contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt).inv hlc)
        exact (Complex.ofRealCLM.contDiff.comp hφ).contDiffAt.mul hZat
      · have he : (fun s => (φ s : ℂ) * Z s r) =ᶠ[𝓝 l] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hl] with s hs'
          have h0 : φ s = 0 := by by_contra hne; exact hs' (subset_tsupport φ hne)
          simp [h0]
        exact contDiffAt_const.congr_of_eventuallyEq he
    · have h0 : (fun l => (φ l : ℂ) * Z l r) = fun _ => 0 := by
        funext l; simp [Z, (rg_modalZ_zero (hRs l) l hr).2]
      rw [h0]; exact contDiff_const
  constructor
  · intro x _ k hkm j
    fin_cases j
    · exact (hband_both x R (hreg x).1 (x 0 / rad2 x)).1 k hkm
    · exact (hband_both x R (hreg x).1 (x 1 / rad2 x)).1 k hkm
    · change axialFourier (fun z => ((rgPacket φ (fun l => modalZ l (R l)) (rad2 x) z : ℝ) : ℂ)) k = 0
      simpa only [mul_one] using (hband_both x (fun l => modalZ l (R l)) (hreg x).2 1).1 k hkm
  · intro x _ j
    fin_cases j
    · exact (hband_both x R (hreg x).1 (x 0 / rad2 x)).2
    · exact (hband_both x R (hreg x).1 (x 1 / rad2 x)).2
    · change Integrable (fun z : ℝ => ((rgPacket φ (fun l => modalZ l (R l)) (rad2 x) z : ℝ) : ℂ))
      simpa only [mul_one] using (hband_both x (fun l => modalZ l (R l)) (hreg x).2 1).2

private lemma rg_supported_smul {k₀ k₁ : ℝ} {u : Space2 → ℝ → Space3}
    (hu : SupportedInFreqBand k₀ k₁ u) (c : ℝ) :
    SupportedInFreqBand k₀ k₁ (fun x z => c • u x z) := by
  intro x hx k hk j
  have he := hu x hx k hk j
  have hf : (fun z => ((c • u x z) j : ℂ)) =
      fun z => (c : ℂ) * (u x z j : ℂ) := by
    funext z
    change ((c * u x z j : ℝ) : ℂ) = _
    exact Complex.ofReal_mul _ _
  rw [hf]
  unfold axialFourier at he ⊢
  simp_rw [mul_left_comm (Complex.exp _) (c : ℂ)]
  rw [integral_const_mul, mul_left_comm, he, mul_zero]

private lemma rg_axial_plancherel {g : ℝ → ℂ}
    (h₁ : Integrable g) (h₂ : MemLp g 2) :
    Integrable (fun z => ‖axialInvFourier g z‖ ^ 2) ∧
    (∫ z : ℝ, ‖axialInvFourier g z‖ ^ 2) = ∫ k : ℝ, ‖g k‖ ^ 2 := by
  let a := (-(2 * Real.pi))⁻¹
  have hp : 0 < 2 * Real.pi := by positivity
  have hnorm (z : ℝ) : ‖axialInvFourier g z‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ‖𝓕 g (a * z)‖ ^ 2 := by
    rw [rg_axial_rescale, norm_mul, mul_pow]
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hp.le, a]
  have he : (∫ z : ℝ, ‖axialInvFourier g z‖ ^ 2) =
      ∫ k : ℝ, ‖g k‖ ^ 2 := by
    simp_rw [hnorm]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun x => ‖𝓕 g x‖ ^ 2) a, smul_eq_mul,
      MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.integral_norm_sq_fourier_eq
        h₁ h₂]
    simp only [a, abs_neg, inv_inv, abs_of_pos hp]
    field_simp
  refine ⟨?_, he⟩
  by_contra hn
  have hz : (∫ k : ℝ, ‖g k‖ ^ 2) = 0 := he.symm.trans (integral_undef hn)
  have hi : Integrable (fun k => ‖g k‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₂
  have hae := (integral_eq_zero_iff_of_nonneg (fun k => sq_nonneg ‖g k‖) hi).mp hz
  have hzero (z : ℝ) : axialInvFourier g z = 0 := by
    unfold axialInvFourier
    have heq : (fun k : ℝ => Complex.exp (Complex.I * ((k * z : ℝ) : ℂ)) * g k)
        =ᵐ[volume] fun _ => (0 : ℂ) := by
      filter_upwards [hae] with k hk
      have hk' : g k = 0 := by simpa using hk
      simp [hk']
    rw [integral_congr_ae heq]
    simp
  apply hn
  simp [hzero]

private lemma rg_packet_plancherel {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (_hk : k₀ < k₁)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hs : tsupport φ ⊆ Ioo k₀ k₁)
    {R : ℝ → ℝ → ℂ} {r : ℝ} (hR : ContinuousOn (fun k => R k r) (Icc k₀ k₁)) :
    Integrable (fun z => rgPacket φ R r z ^ 2) ∧
    (∫ z : ℝ, rgPacket φ R r z ^ 2) =
      2 * ∫ k in Icc k₀ k₁, φ k ^ 2 * ‖R k r‖ ^ 2 := by
  obtain ⟨g, hg, hgc, _, he, hmass⟩ := rg_spectrum hk₀ hφ hs hR
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hm : MemLp g 2 := by
    apply hg.memLp_of_hasCompactSupport
    exact hgc
  obtain ⟨hint, heq⟩ := rg_axial_plancherel hi hm
  have hn (z : ℝ) : ‖axialInvFourier g z‖ ^ 2 = rgPacket φ R r z ^ 2 := by
    rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hn] at hint heq
  exact ⟨hint, heq.trans hmass⟩

private lemma rg_band_integrable {k₀ k₁ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    {R : ℝ → ℝ → ℂ}
    (hR : ContinuousOn (Function.uncurry R) (Icc k₀ k₁ ×ˢ Ioo (0 : ℝ) 1))
    (hi : ∀ k ∈ Icc k₀ k₁,
      IntegrableOn (fun r => ‖R k r‖ ^ 2 * r) (Ioo (0 : ℝ) 1))
    {B : ℝ} (hB : ∀ k ∈ Icc k₀ k₁, radL2Sq (R k) ≤ B) :
    Integrable (fun p : ℝ × ℝ => φ p.1 ^ 2 * (‖R p.1 p.2‖ ^ 2 * p.2))
      ((volume.restrict (Icc k₀ k₁)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let f := fun p : ℝ × ℝ => φ p.1 ^ 2 * (‖R p.1 p.2‖ ^ 2 * p.2)
  let μ := volume.restrict (Icc k₀ k₁)
  let ρ := volume.restrict (Ioo (0 : ℝ) 1)
  have hf : ContinuousOn f (Icc k₀ k₁ ×ˢ Ioo (0 : ℝ) 1) :=
    ((hφ.comp continuous_fst).pow 2).continuousOn.mul
      ((hR.norm.pow 2).mul continuous_snd.continuousOn)
  have hfm : AEStronglyMeasurable f (μ.prod ρ) := by
    unfold μ ρ
    rw [Measure.prod_restrict]
    exact hf.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Ioo)
  apply (integrable_prod_iff hfm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with k hk
    exact (hi k hk).const_mul (φ k ^ 2)
  · have hb : Integrable (fun k => φ k ^ 2 * B) μ :=
      ((hφ.pow 2).mul continuous_const).integrableOn_Icc
    apply hb.mono' hfm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with k hk
    have he : (∫ r, ‖f (k, r)‖ ∂ρ) = φ k ^ 2 * radL2Sq (R k) := by
      calc
        _ = ∫ r, f (k, r) ∂ρ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact Real.norm_of_nonneg
            (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hr.1.le))
        _ = _ := by
          simp only [f, ρ, radL2Sq, integral_const_mul]
    rw [he, Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg _) (rg_radL2Sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hB k hk) (sq_nonneg _)

private lemma rg_packet_slice {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < k₁)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hs : tsupport φ ⊆ Ioo k₀ k₁)
    {R : ℝ → ℝ → ℂ}
    (hR : ContinuousOn (Function.uncurry R) (Icc k₀ k₁ ×ˢ Ioo (0 : ℝ) 1))
    (hi : ∀ k ∈ Icc k₀ k₁,
      IntegrableOn (fun r => ‖R k r‖ ^ 2 * r) (Ioo (0 : ℝ) 1))
    {B : ℝ} (hB : ∀ k ∈ Icc k₀ k₁, radL2Sq (R k) ≤ B) :
    rgSlice volume (rgPacket φ R)
      (2 * ∫ k in Icc k₀ k₁, φ k ^ 2 * radL2Sq (R k)) ∧
    IntegrableOn (fun k => φ k ^ 2 * radL2Sq (R k)) (Icc k₀ k₁) := by
  let f := fun k r => φ k ^ 2 * (‖R k r‖ ^ 2 * r)
  let μ := volume.restrict (Icc k₀ k₁)
  let ρ := volume.restrict (Ioo (0 : ℝ) 1)
  have hf : Integrable (Function.uncurry f) (μ.prod ρ) :=
    rg_band_integrable hφ hR hi hB
  have hleft : Integrable (fun k => ∫ r, f k r ∂ρ) μ := hf.integral_prod_left
  have hright : Integrable (fun r => ∫ k, f k r ∂μ) ρ := hf.integral_prod_right
  have he : (fun k => ∫ r, f k r ∂ρ) =
      fun k => φ k ^ 2 * radL2Sq (R k) := by
    funext k
    simp only [f, ρ, radL2Sq, integral_const_mul]
  rw [he] at hleft
  have hp : ∀ r ∈ Ioo (0 : ℝ) 1,
      Integrable (fun z => rgPacket φ R r z ^ 2) ∧
      (∫ z : ℝ, rgPacket φ R r z ^ 2) =
        2 * ∫ k in Icc k₀ k₁, φ k ^ 2 * ‖R k r‖ ^ 2 := by
    intro r hr
    apply rg_packet_plancherel hk₀ hk hφ hs
    exact hR.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun k hk' => ⟨hk', hr⟩)
  have hae : (fun r => (∫ z : ℝ, rgPacket φ R r z ^ 2) * r) =ᵐ[ρ]
      fun r => 2 * ∫ k, f k r ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [(hp r hr).2]
    simp only [f, μ, ← mul_assoc, integral_mul_const]
  refine ⟨⟨fun r hr => (hp r hr).1, (hright.const_mul 2).congr hae.symm, ?_⟩, hleft⟩
  change (∫ r, (∫ z : ℝ, rgPacket φ R r z ^ 2) * r ∂ρ) =
    2 * ∫ k, φ k ^ 2 * radL2Sq (R k) ∂μ
  rw [integral_congr_ae hae, integral_const_mul, ← he]
  exact congrArg (fun t : ℝ => 2 * t) (integral_integral_swap hf).symm

private lemma rg_modalZ_band_continuous {k₀ k₁ : ℝ} (hk₀ : 0 < k₀)
    {R : ℝ → ℝ → ℂ} (hR : ContDiff ℝ ∞ (Function.uncurry R)) :
    ContinuousOn (fun p : ℝ × ℝ => modalZ p.1 (R p.1) p.2)
      (Icc k₀ k₁ ×ˢ Ioo (0 : ℝ) 1) := by
  have hd := (rg_joint_deriv hR).continuous
  have h₀ := hR.continuous
  intro p hp
  have hr : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.2.1.ne'
  have hk : Complex.I * (p.1 : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (hk₀.trans_le hp.1.1).ne')
  apply ContinuousAt.continuousWithinAt
  exact (hd.continuousAt.add
    (h₀.continuousAt.div (Complex.continuous_ofReal.comp continuous_snd).continuousAt
      hr)).neg.div
    (continuousAt_const.mul
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt) hk

private lemma rg_band_mass_bounds {k₀ k₁ b M q : ℝ}
    (hb : 0 < b) (hM : 0 < M) (hq : 0 < q)
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hp : ∃ p ∈ Ioo k₀ k₁, φ p ≠ 0)
    {X Y : ℝ → ℝ}
    (hiX : IntegrableOn (fun k => φ k ^ 2 * X k ^ 2) (Icc k₀ k₁))
    (hiY : IntegrableOn (fun k => φ k ^ 2 * Y k ^ 2) (Icc k₀ k₁))
    (hx : ∀ k ∈ Icc k₀ k₁, 0 < X k ∧ X k ≤ M)
    (hy : ∀ k ∈ Icc k₀ k₁, b * q ≤ Y k) :
    let A := ∫ k in Icc k₀ k₁, φ k ^ 2 * X k ^ 2
    let B := ∫ k in Icc k₀ k₁, φ k ^ 2 * Y k ^ 2
    0 < Real.sqrt (4 * Real.pi * A) ∧
    b / M * q * Real.sqrt (4 * Real.pi * A) ≤ Real.sqrt (4 * Real.pi * B) := by
  let A := ∫ k in Icc k₀ k₁, φ k ^ 2 * X k ^ 2
  let B := ∫ k in Icc k₀ k₁, φ k ^ 2 * Y k ^ 2
  let p := b / M * q
  have hp₀ : 0 < p := by unfold p; positivity
  obtain ⟨k, hkm, hkn⟩ := hp
  have hnb : Icc k₀ k₁ ∈ 𝓝 k := Icc_mem_nhds hkm.1 hkm.2
  have hA : 0 < A := by
    apply rg_integral_pos measurableSet_Icc hiX
      (fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hnb
    filter_upwards [hnb, hφ.continuousAt.eventually_ne hkn] with x hx' hnx
    exact mul_ne_zero (pow_ne_zero _ hnx) (pow_ne_zero _ (hx x hx').1.ne')
  have hAB : p ^ 2 * A ≤ B := by
    unfold A B
    rw [← integral_const_mul]
    apply integral_mono_ae (hiX.const_mul _) hiY
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx'
    have h₁ := (hx x hx').1
    have h₂ : p * X x ≤ Y x := by
      calc
        _ ≤ p * M := mul_le_mul_of_nonneg_left (hx x hx').2 hp₀.le
        _ = b * q := by unfold p; field_simp
        _ ≤ _ := hy x hx'
    calc
      _ = φ x ^ 2 * (p * X x) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hp₀.le h₁.le) h₂ 2) (sq_nonneg _)
  change 0 < Real.sqrt (4 * Real.pi * A) ∧
    p * Real.sqrt (4 * Real.pi * A) ≤ Real.sqrt (4 * Real.pi * B)
  refine ⟨Real.sqrt_pos.2 (by positivity), ?_⟩
  calc
    _ = Real.sqrt (p ^ 2 * (4 * Real.pi * A)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp₀.le]
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      calc
        _ = 4 * Real.pi * (p ^ 2 * A) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hAB (by positivity)

private lemma rg_infinite_gain (P : PipeLinearEvolution)
    {ν k₀ k₁ t b M q : ℝ} (hν : 0 < ν) (hk₀ : 0 < k₀) (hk : k₀ < k₁)
    (ht : 0 ≤ t) (hb : 0 < b) (hM : 0 < M) (hq : 0 < q)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo k₀ k₁) (hp : ∃ p ∈ Ioo k₀ k₁, φ p ≠ 0)
    {R : ℝ → ℝ → ℂ} (hR : ContDiff ℝ ∞ (Function.uncurry R))
    (hcore : ∀ k, IsRadialCore (R k))
    (hRs : ∀ k, tsupport (R k) ⊆ Icc (1 / 4 : ℝ) (3 / 4))
    (hx : ∀ k ∈ Icc k₀ k₁, 0 < modalHk (R k) (modalZ k (R k)) ∧
      modalHk (R k) (modalZ k (R k)) ≤ M)
    (hy : ∀ k ∈ Icc k₀ k₁, b * q ≤ radL2 (P.solR ν k (R k) t)) :
    let u := realBandPacket φ R (fun k => modalZ k (R k))
    0 < pipeInfiniteL2Norm u ∧
    b / M * q * pipeInfiniteL2Norm u ≤
      pipeInfiniteRadialL2Norm (P.evolInfinite ν u t) ∧
    (∀ x ∈ Disk, Integrable (fun z : ℝ => ‖u x z‖ ^ 2)) ∧
    IntegrableOn (fun x => ∫ z : ℝ, ‖u x z‖ ^ 2) Disk ∧
    (∀ x ∈ Disk, Integrable (fun z : ℝ => |radialComp (P.evolInfinite ν u t) x z| ^ 2)) ∧
    IntegrableOn (fun x => ∫ z : ℝ, |radialComp (P.evolInfinite ν u t) x z| ^ 2) Disk := by
  let Z := fun k => modalZ k (R k)
  let S := fun k => P.solR ν k (R k) t
  let X := fun k => modalHk (R k) (Z k)
  let Y := fun k => radL2 (S k)
  let u := realBandPacket φ R Z
  have hK₀ : (0 : ℝ) ∉ Icc k₀ k₁ := fun h => hk₀.not_ge h.1
  have hδ : ∃ δ > 0, δ < 1 / 2 ∧ ∀ k ∈ Icc k₀ k₁,
      tsupport (R k) ⊆ Icc δ (1 - δ) := by
    refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    intro k _
    convert hRs k using 1
    norm_num
  have hRi := fun k => rg_initial_integrable (hcore k) (hRs k) k
  have hRb : ∀ k ∈ Icc k₀ k₁, radL2Sq (R k) ≤ M ^ 2 := by
    intro k hkm
    have hsq := pow_le_pow_left₀ (hx k hkm).1.le (hx k hkm).2 2
    rw [rg_modal_sq] at hsq
    exact (le_add_of_nonneg_right (rg_radL2Sq_nonneg _)).trans hsq
  have hZb : ∀ k ∈ Icc k₀ k₁, radL2Sq (Z k) ≤ M ^ 2 := by
    intro k hkm
    have hsq := pow_le_pow_left₀ (hx k hkm).1.le (hx k hkm).2 2
    rw [rg_modal_sq] at hsq
    exact (le_add_of_nonneg_left (rg_radL2Sq_nonneg _)).trans hsq
  obtain ⟨C, hC, henergy⟩ :=
    sol_energy_inequality P.toModalLinearFlow isCompact_Icc hK₀
  have hSb : ∀ k ∈ Icc k₀ k₁, radL2Sq (S k) ≤ (C * Real.exp t * M) ^ 2 := by
    intro k hkm
    have he := (henergy hν hkm ht (hcore k)).1 t ⟨ht, le_rfl⟩
    have hle : radL2 (S k) ≤ C * Real.exp t * M :=
      (rg_rad_le_modal _ _).trans
        (he.trans (mul_le_mul_of_nonneg_left (hx k hkm).2 (by positivity)))
    rw [← rg_radL2_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hSi : ∀ k ∈ Icc k₀ k₁, IntegrableOn
      (fun r => ‖S k r‖ ^ 2 * r) (Ioo (0 : ℝ) 1) := by
    intro k hkm
    exact (P.sol_slice_integrable hν (hk₀.trans_le hkm.1).ne' (hcore k) t ht).1
  have hSc : ContinuousOn (Function.uncurry S) (Icc k₀ k₁ ×ˢ Ioo (0 : ℝ) 1) :=
    P.solR_band_continuous hν hk₀ hk hR hδ t ht
  have hZc : ContinuousOn (Function.uncurry Z) (Icc k₀ k₁ ×ˢ Ioo (0 : ℝ) 1) :=
    rg_modalZ_band_continuous hk₀ hR
  obtain ⟨hslR, hiR⟩ := rg_packet_slice hk₀ hk hφ.continuous hs
    hR.continuous.continuousOn (fun k _ => (hRi k).1) hRb
  obtain ⟨hslZ, hiZ⟩ := rg_packet_slice hk₀ hk hφ.continuous hs
    hZc (fun k _ => (hRi k).2) hZb
  obtain ⟨hslS, hiS⟩ := rg_packet_slice hk₀ hk hφ.continuous hs hSc hSi hSb
  have hiX : IntegrableOn (fun k => φ k ^ 2 * X k ^ 2) (Icc k₀ k₁) := by
    simp only [X, rg_modal_sq, mul_add]
    exact hiR.add hiZ
  have hiY : IntegrableOn (fun k => φ k ^ 2 * Y k ^ 2) (Icc k₀ k₁) := by
    simp only [Y, rg_radL2_sq]
    exact hiS
  have htotal : pipeInfiniteL2Norm u =
      Real.sqrt (4 * Real.pi * ∫ k in Icc k₀ k₁, φ k ^ 2 * X k ^ 2) := by
    change rgTotal volume (realBandPacket φ R Z) = _
    rw [rg_packet_eq, rg_lift_total hslR hslZ]
    simp only [X, rg_modal_sq, mul_add]
    rw [integral_add hiR hiZ]
    congr 1
    ring
  have he_band := P.evolInfinite_band hν hk₀ hk hφ hc hs hR hδ t ht
  have hobs : pipeInfiniteRadialL2Norm (P.evolInfinite ν u t) =
      Real.sqrt (4 * Real.pi * ∫ k in Icc k₀ k₁, φ k ^ 2 * Y k ^ 2) := by
    change rgObserved volume (P.evolInfinite ν u t) = _
    rw [rg_observed_formula hslS he_band]
    simp only [Y, rg_radL2_sq]
    congr 1
    ring
  have hu_slice : ∀ x ∈ Disk, Integrable (fun z : ℝ => ‖u x z‖ ^ 2) := by
    intro x hx
    by_cases hr : rad2 x = 0
    · have hzero : (fun z : ℝ => ‖u x z‖ ^ 2) = fun _ => 0 := by
        funext z
        have h0 : u x z = 0 := by
          have hc0 := rg_packet_compatible hk₀ hk hφ hc hs hR hRs
          have hlt : rad2 x < 1 / 4 := by rw [hr]; norm_num
          have h1 := rg_lift_near_axis hc0 1 hlt z
          rw [one_smul] at h1
          simpa [u, rg_packet_eq] using h1
        simp [h0]
      rw [hzero]; exact integrable_zero _ _ _
    · have hm := rg_rad_mem hx hr
      have heq : (fun z : ℝ => ‖u x z‖ ^ 2) =
          fun z : ℝ => rgPacket φ R (rad2 x) z ^ 2 + rgPacket φ Z (rad2 x) z ^ 2 := by
        funext z
        simpa [u, rg_packet_eq] using rg_lift_norm (rgPacket φ R) (rgPacket φ Z) hr z
      rw [heq]
      exact (hslR.1 _ hm).add (hslZ.1 _ hm)
  have hu_disk : IntegrableOn (fun x => ∫ z : ℝ, ‖u x z‖ ^ 2) Disk := by
    apply rg_polar_integrable _ (fun r => (∫ z : ℝ, rgPacket φ R r z ^ 2) + (∫ z : ℝ, rgPacket φ Z r z ^ 2))
    · intro x hx hr
      have hm := rg_rad_mem hx hr
      have heq : (fun z : ℝ => ‖u x z‖ ^ 2) =
          fun z : ℝ => rgPacket φ R (rad2 x) z ^ 2 + rgPacket φ Z (rad2 x) z ^ 2 := by
        funext z
        simpa [u, rg_packet_eq] using rg_lift_norm (rgPacket φ R) (rgPacket φ Z) hr z
      rw [heq]
      exact integral_add (hslR.1 _ hm) (hslZ.1 _ hm)
    · simp only [add_mul]
      exact hslR.2.1.add hslZ.2.1
  have hv_slice : ∀ x ∈ Disk, Integrable (fun z : ℝ => |radialComp (P.evolInfinite ν u t) x z| ^ 2) := by
    intro x hx
    by_cases hr : rad2 x = 0
    · have hzero : (fun z : ℝ => |radialComp (P.evolInfinite ν u t) x z| ^ 2) = fun _ => 0 := by
        funext z
        have hb0 : radialComp (P.evolInfinite ν u t) x z = 0 := by
          simpa [u, Z, hr] using he_band x hx z
        simp [hb0]
      rw [hzero]; exact integrable_zero _ _ _
    · have hm := rg_rad_mem hx hr
      have heq : (fun z : ℝ => |radialComp (P.evolInfinite ν u t) x z| ^ 2) =
          fun z : ℝ => rgPacket φ S (rad2 x) z ^ 2 := by
        funext z
        have hb1 : radialComp (P.evolInfinite ν u t) x z = rgPacket φ S (rad2 x) z := by
          simpa [u, Z, S, rgPacket, hr] using he_band x hx z
        rw [hb1, sq_abs]
      rw [heq]
      exact hslS.1 _ hm
  have hv_disk : IntegrableOn (fun x => ∫ z : ℝ, |radialComp (P.evolInfinite ν u t) x z| ^ 2) Disk := by
    apply rg_polar_integrable _ (fun r => ∫ z : ℝ, rgPacket φ S r z ^ 2)
    · intro x hx hr
      have heq : (fun z : ℝ => |radialComp (P.evolInfinite ν u t) x z| ^ 2) =
          fun z : ℝ => rgPacket φ S (rad2 x) z ^ 2 := by
        funext z
        have hb1 : radialComp (P.evolInfinite ν u t) x z = rgPacket φ S (rad2 x) z := by
          simpa [u, Z, S, rgPacket, hr] using he_band x hx z
        rw [hb1, sq_abs]
      rw [heq]
    · exact hslS.2.1
  have hbm := rg_band_mass_bounds hb hM hq hφ.continuous hp hiX hiY hx hy
  refine ⟨?_, ?_, hu_slice, hu_disk, hv_slice, hv_disk⟩
  · rw [htotal]; exact hbm.1
  · rw [htotal, hobs]; exact hbm.2

/-- Proof of **Corollary 1.2, infinite pipe** (`\label{gain}`). -/
theorem corollary_1_2_infinite_proof (P : PipeLinearEvolution)
    {a k₀ k₁ : ℝ} (ha : 0 < a) (hk₀ : 0 < k₀) (hk : k₀ < k₁) :
    ∃ c > 0, ∃ ν₀ > 0,
      ∀ ν ∈ Set.Ioo (0 : ℝ) ν₀,
        ∃ u₀ : Space2 → ℝ → Space3,
          IsSmoothInfinitePipeField u₀ ∧
          IsAxisymmetricNoSwirl u₀ ∧
          IsNoSlipPipe u₀ ∧
          IsDivFreePipe u₀ ∧
          (∀ x ∈ Disk, ∀ j : Fin 3, Integrable (fun z : ℝ => (u₀ x z j : ℂ))) ∧
          SupportedInFreqBand k₀ k₁ u₀ ∧
          (∀ x ∈ Disk, Integrable (fun z : ℝ => ‖u₀ x z‖ ^ 2)) ∧
          IntegrableOn (fun x => ∫ z : ℝ, ‖u₀ x z‖ ^ 2) Disk ∧
          pipeInfiniteL2Norm u₀ = 1 ∧
          (∀ x ∈ Disk, Integrable (fun z : ℝ =>
            |radialComp (P.evolInfinite ν u₀ (a * ν ^ (-(1 / 3 : ℝ)))) x z| ^ 2)) ∧
          IntegrableOn (fun x => ∫ z : ℝ,
            |radialComp (P.evolInfinite ν u₀ (a * ν ^ (-(1 / 3 : ℝ)))) x z| ^ 2) Disk ∧
          pipeInfiniteRadialL2Norm (P.evolInfinite ν u₀ (a * ν ^ (-(1 / 3 : ℝ)))) ≥
            c * ν ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨b, hb, M, hM, ν₀, hν₀, hgain⟩ :=
    rg_uniform_gain P.toModalLinearFlow (k₁ := k₁) ha hk₀
  obtain ⟨φ, hφ, hc, hs, hp⟩ := rg_envelope hk
  refine ⟨b / M, div_pos hb hM, ν₀, hν₀, ?_⟩
  intro ν hν
  let h := ν ^ (1 / 3 : ℝ)
  let q := ν ^ (-(1 / 3 : ℝ))
  let R := fun k => oscDataR k a h coreBumpC
  let u := realBandPacket φ R (fun k => modalZ k (R k))
  let t := a / h
  have hh : 0 < h := Real.rpow_pos_of_pos hν.1 _
  have hq : 0 < q := Real.rpow_pos_of_pos hν.1 _
  have ht : 0 ≤ t := (div_pos ha hh).le
  have heqt : a * ν ^ (-(1 / 3 : ℝ)) = t := by
    rw [Real.rpow_neg hν.1.le, ← div_eq_mul_inv]
  have hR : ContDiff ℝ ∞ (Function.uncurry R) := rg_data_smooth a h
  have hcore : ∀ k, IsRadialCore (R k) :=
    fun _ => oscDataR_isRadialCore hh.ne' coreBumpC_isRadialCore
  have hRs : ∀ k, tsupport (R k) ⊆ Icc (1 / 4 : ℝ) (3 / 4) :=
    fun k => rg_data_support k a h
  have hx : ∀ k ∈ Icc k₀ k₁, 0 < modalHk (R k) (modalZ k (R k)) ∧
      modalHk (R k) (modalZ k (R k)) ≤ M := by
    intro k hkm
    exact ⟨(hgain ν hν k hkm).1, (hgain ν hν k hkm).2.1⟩
  have hy : ∀ k ∈ Icc k₀ k₁, b * q ≤ radL2 (P.solR ν k (R k) t) := by
    intro k hkm
    exact (hgain ν hν k hkm).2.2
  have hraw := rg_infinite_gain P hν.1 hk₀ hk ht hb hM hq
    hφ hc hs hp hR hcore hRs hx hy
  have hu : 0 < rgTotal volume u := hraw.1
  have hg : b / M * q * rgTotal volume u ≤ rgObserved volume (P.evolInfinite ν u t) :=
    hraw.2.1
  have hu_slice := hraw.2.2.1
  have hu_disk := hraw.2.2.2.1
  have hv_slice := hraw.2.2.2.2.1
  have hv_disk := hraw.2.2.2.2.2
  let c := (rgTotal volume u)⁻¹
  have hc0 : 0 ≤ c := (inv_pos.mpr hu).le
  have hn := rg_normalize volume u (fun v => P.evolInfinite ν v t)
    (fun d x z => P.evolInfinite_smul ν d u t x z) hu hg
  have hprop : IsSmoothInfinitePipeField (fun x z => c • u x z) ∧
      IsAxisymmetricNoSwirl (fun x z => c • u x z) ∧
      IsNoSlipPipe (fun x z => c • u x z) ∧
      IsDivFreePipe (fun x z => c • u x z) := by
    unfold u
    rw [rg_packet_eq]
    exact rg_lift_properties (rg_packet_compatible hk₀ hk hφ hc hs hR hRs) c
  obtain ⟨hfreq, hL1⟩ := rg_packet_supported hk₀ hk hφ hc hs hR hRs
  have hL1_smul : ∀ x ∈ Disk, ∀ j : Fin 3, Integrable (fun z : ℝ => ((c • u x z) j : ℂ)) := by
    intro x hx j
    have heq : (fun z : ℝ => ((c • u x z) j : ℂ)) = fun z => (c : ℂ) * (u x z j : ℂ) := by
      funext z
      change ((c * u x z j : ℝ) : ℂ) = _
      exact Complex.ofReal_mul _ _
    rw [heq]
    exact (hL1 x hx j).const_mul (c : ℂ)
  have hu_slice_smul : ∀ x ∈ Disk, Integrable (fun z : ℝ => ‖c • u x z‖ ^ 2) := by
    intro x hx
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, mul_pow]
    exact (hu_slice x hx).const_mul (c ^ 2)
  have hu_disk_smul : IntegrableOn (fun x => ∫ z : ℝ, ‖c • u x z‖ ^ 2) Disk := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, mul_pow, integral_const_mul]
    exact hu_disk.const_mul (c ^ 2)
  have hevol_eq : P.evolInfinite ν (fun x z => c • u x z) t = fun x z => c • P.evolInfinite ν u t x z :=
    funext fun x => funext fun z => P.evolInfinite_smul ν c u t x z
  have hv_slice_smul : ∀ x ∈ Disk,
      Integrable (fun z : ℝ => |radialComp (P.evolInfinite ν (fun x z => c • u x z) t) x z| ^ 2) := by
    intro x hx
    rw [hevol_eq]
    simp only [rg_radial_smul, abs_mul, abs_of_nonneg hc0, mul_pow]
    exact (hv_slice x hx).const_mul (c ^ 2)
  have hv_disk_smul :
      IntegrableOn (fun x => ∫ z : ℝ, |radialComp (P.evolInfinite ν (fun x z => c • u x z) t) x z| ^ 2) Disk := by
    rw [hevol_eq]
    simp only [rg_radial_smul, abs_mul, abs_of_nonneg hc0, mul_pow, integral_const_mul]
    exact hv_disk.const_mul (c ^ 2)
  refine ⟨fun x z => c • u x z, hprop.1, hprop.2.1, hprop.2.2.1,
    hprop.2.2.2, hL1_smul, rg_supported_smul hfreq c, hu_slice_smul, hu_disk_smul, hn.1, ?_, ?_, ?_⟩
  · rw [heqt]; exact hv_slice_smul
  · rw [heqt]; exact hv_disk_smul
  · rw [heqt]; exact hn.2

end PipeRadialGrowth
