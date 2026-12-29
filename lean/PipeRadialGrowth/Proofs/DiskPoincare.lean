-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipeRadialGrowth.Defs.Core
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Dirichlet Poincaré inequality on the unit disk `𝔻`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PipeRadialGrowth

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-- Helper: `x ∈ Disk ↔ ‖x‖ < 1`. -/
lemma mem_disk_iff_norm_lt_one (x : Space2) : x ∈ Disk ↔ ‖x‖ < 1 := by
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  constructor
  · intro hx
    have h1 : ‖x‖ ^ 2 < 1 ^ 2 := by rw [hsq, one_pow]; exact hx
    nlinarith [norm_nonneg x]
  · intro hx
    change x 0 ^ 2 + x 1 ^ 2 < 1
    rw [← hsq]
    nlinarith [norm_nonneg x]

/-- Helper: `x ∈ ClosedDisk ↔ ‖x‖ ≤ 1`. -/
lemma mem_closedDisk_iff_norm_le_one (x : Space2) : x ∈ ClosedDisk ↔ ‖x‖ ≤ 1 := by
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  constructor
  · intro hx
    have h1 : ‖x‖ ^ 2 ≤ 1 ^ 2 := by rw [hsq, one_pow]; exact hx
    nlinarith [norm_nonneg x]
  · intro hx
    change x 0 ^ 2 + x 1 ^ 2 ≤ 1
    rw [← hsq]
    nlinarith [norm_nonneg x]

lemma disk_eq_ball : Disk = Metric.ball (0 : Space2) 1 := by
  ext x; simp [mem_disk_iff_norm_lt_one, Metric.mem_ball, dist_zero_right]

lemma closedDisk_eq_closedBall : ClosedDisk = Metric.closedBall (0 : Space2) 1 := by
  ext x; simp [mem_closedDisk_iff_norm_le_one, Metric.mem_closedBall, dist_zero_right]

lemma disk_isOpen : IsOpen Disk := by
  rw [disk_eq_ball]; exact Metric.isOpen_ball

lemma closedDisk_isCompact : IsCompact ClosedDisk := by
  rw [closedDisk_eq_closedBall]; exact isCompact_closedBall 0 1

lemma disk_subset_closedDisk : Disk ⊆ ClosedDisk := fun x hx => by
  change x 0 ^ 2 + x 1 ^ 2 ≤ 1
  exact le_of_lt hx

lemma closedDisk_uniqueDiffOn : UniqueDiffOn ℝ ClosedDisk := by
  rw [closedDisk_eq_closedBall]
  refine uniqueDiffOn_convex (convex_closedBall (0 : Space2) 1) ?_
  refine ⟨0, ?_⟩
  rw [interior_closedBall (0 : Space2) zero_ne_one.symm]
  exact Metric.mem_ball_self zero_lt_one

/-- Measure-preserving equivalence `Space2 ≃ᵐ ℝ × ℝ`. -/
def space2EquivProd : Space2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

lemma space2EquivProd_measurePreserving :
    MeasurePreserving space2EquivProd (volume : Measure Space2) (volume : Measure (ℝ × ℝ)) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_toLp (Fin 2)).symm

lemma space2EquivProd_symm_apply (a b : ℝ) :
    space2EquivProd.symm (a, b) 0 = a ∧ space2EquivProd.symm (a, b) 1 = b := by
  constructor <;> simp [space2EquivProd, MeasurableEquiv.finTwoArrow]

/-- Elementary 1D Cauchy--Schwarz for continuous functions on `[a, b]`:
`(∫ t in a..b, f t)^2 ≤ (b - a) * ∫ t in a..b, (f t)^2`. -/
lemma sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  have hint1 : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun t => (f t) ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  set I1 : ℝ := ∫ t in a..b, f t
  set I2 : ℝ := ∫ t in a..b, (f t) ^ 2
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * (b - a) - 2 * c * I1 + I2 := by
    intro c
    have heq : c ^ 2 * (b - a) - 2 * c * I1 + I2 = ∫ t in a..b, (f t - c) ^ 2 := by
      have h1 : ∫ t in a..b, (f t - c) ^ 2 =
          ∫ t in a..b, ((f t) ^ 2 - 2 * c * f t + c ^ 2) :=
        intervalIntegral.integral_congr fun t _ => by ring
      rw [h1]
      have ha : IntervalIntegrable (fun t => (f t) ^ 2 - 2 * c * f t) volume a b :=
        hint2.sub (hint1.const_mul (2 * c))
      rw [intervalIntegral.integral_add ha intervalIntegrable_const,
        intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [I1, I2]; ring
    rw [heq]
    exact intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  by_cases hba : b - a = 0
  · have heq : a = b := by linarith
    subst heq; simp [I1, I2]
  · have hpos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hba)
    have hmin := hquad (I1 / (b - a))
    have hsimp : (I1 / (b - a)) ^ 2 * (b - a) - 2 * (I1 / (b - a)) * I1 + I2 =
        ((b - a) * I2 - I1 ^ 2) / (b - a) := by
      field_simp [hba]; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Elementary 2D Poincaré bound `normL2DiskSq ψ ≤ 4 * normGradL2DiskSq ψ` for `ψ ∈ C^∞_c(𝔻)`. -/
lemma disk_poincare_quarter {ψ : Space2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (_hcs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Disk) :
    normL2DiskSq ψ ≤ 4 * normGradL2DiskSq ψ := by
  have hzero_out : ∀ x, x ∉ Disk → ψ x = 0 := fun x hx => by
    by_contra hne
    exact hx (hsub (subset_tsupport ψ (Function.mem_support.mpr hne)))
  have hderiv_zero_out : ∀ x, x ∉ Disk → partial2 0 ψ x = 0 := fun x hx => by
    have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have hx' : x ∈ (tsupport ψ)ᶜ := fun hm => hx (hsub hm)
    have hev : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx'] with y hy
      by_contra hne
      exact hy (subset_tsupport ψ (Function.mem_support.mpr hne))
    unfold partial2
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp
  have hsymm_eq : (space2EquivProd.symm : ℝ × ℝ → Space2) = fun p =>
      p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext ⟨a, b⟩ i
    fin_cases i
    · simpa using (space2EquivProd_symm_apply a b).1
    · simpa using (space2EquivProd_symm_apply a b).2
  have hsymm_cont : Continuous (space2EquivProd.symm : ℝ × ℝ → Space2) := by
    rw [hsymm_eq]; fun_prop
  have hline : ∀ y : ℝ,
      (∫ x in (-1 : ℝ)..1, (ψ (space2EquivProd.symm (x, y))) ^ 2) ≤
      4 * ∫ x in (-1 : ℝ)..1, (partial2 0 ψ (space2EquivProd.symm (x, y))) ^ 2 := by
    intro y
    let g : ℝ → ℝ := fun x => ψ (space2EquivProd.symm (x, y))
    let dg : ℝ → ℝ := fun x => partial2 0 ψ (space2EquivProd.symm (x, y))
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (dg x) x := by
      intro x
      have haff : HasDerivAt (fun t : ℝ => space2EquivProd.symm (t, y))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
        have hlin : (fun t : ℝ => space2EquivProd.symm (t, y)) =
            fun t => t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          ext t i
          rw [hsymm_eq]
        rw [hlin]
        simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
          (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      exact (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x haff
    have hdg_cont : Continuous dg :=
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (hsymm_cont.comp (continuous_id.prodMk continuous_const))
    have hg_neg1 : g (-1) = 0 := by
      apply hzero_out
      intro hmem
      change space2EquivProd.symm (-1, y) 0 ^ 2 + space2EquivProd.symm (-1, y) 1 ^ 2 < 1 at hmem
      rw [(space2EquivProd_symm_apply (-1) y).1, (space2EquivProd_symm_apply (-1) y).2] at hmem
      nlinarith [sq_nonneg y]
    have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (g x) ^ 2 ≤ 2 * ∫ t in (-1 : ℝ)..1, (dg t) ^ 2 := by
      intro x hx
      have hftc : g x = ∫ t in (-1 : ℝ)..x, dg t := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hg_deriv t) (hdg_cont.intervalIntegrable (-1) x)
        rw [hg_neg1, sub_zero] at h
        exact h.symm
      rw [hftc]
      calc (∫ t in (-1 : ℝ)..x, dg t) ^ 2
          ≤ (x - (-1)) * ∫ t in (-1 : ℝ)..x, (dg t) ^ 2 :=
            sq_intervalIntegral_le hx.1 hdg_cont.continuousOn
        _ ≤ 2 * ∫ t in (-1 : ℝ)..1, (dg t) ^ 2 := by
            have h1 : x - (-1) ≤ 2 := by linarith [hx.2]
            have h2 : ∫ t in (-1 : ℝ)..x, (dg t) ^ 2 ≤ ∫ t in (-1 : ℝ)..1, (dg t) ^ 2 := by
              have hsplit := intervalIntegral.integral_add_adjacent_intervals
                ((hdg_cont.pow 2).intervalIntegrable (μ := volume) (-1) x)
                ((hdg_cont.pow 2).intervalIntegrable (μ := volume) x 1)
              have hnn : 0 ≤ ∫ t in x..1, (dg t) ^ 2 :=
                intervalIntegral.integral_nonneg hx.2 fun t _ => sq_nonneg _
              dsimp only [Pi.pow_apply] at hsplit
              linarith
            have hnn1 : 0 ≤ ∫ t in (-1 : ℝ)..x, (dg t) ^ 2 :=
              intervalIntegral.integral_nonneg hx.1 fun t _ => sq_nonneg _
            nlinarith [hx.1]
    have hg_cont : Continuous g :=
      hψ.continuous.comp (hsymm_cont.comp (continuous_id.prodMk continuous_const))
    calc ∫ x in (-1 : ℝ)..1, (g x) ^ 2
        ≤ ∫ _x in (-1 : ℝ)..1, (2 * ∫ t in (-1 : ℝ)..1, (dg t) ^ 2) :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((hg_cont.pow 2).intervalIntegrable (-1) 1)
            intervalIntegrable_const hpt
      _ = 4 * ∫ t in (-1 : ℝ)..1, (dg t) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcont_ψsq : Continuous (fun p : ℝ × ℝ => (ψ (space2EquivProd.symm p)) ^ 2) :=
    (hψ.continuous.comp hsymm_cont).pow 2
  have hcont_dψsq : Continuous (fun p : ℝ × ℝ => (partial2 0 ψ (space2EquivProd.symm p)) ^ 2) :=
    (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp hsymm_cont).pow 2
  have hbox_prod_ψ : Integrable (fun p : ℝ × ℝ => (ψ (space2EquivProd.symm p)) ^ 2)
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hcont_ψsq.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hbox_prod_dψ : Integrable (fun p : ℝ × ℝ => (partial2 0 ψ (space2EquivProd.symm p)) ^ 2)
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hcont_dψsq.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hbox_lhs : normL2DiskSq ψ =
      ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, (ψ (space2EquivProd.symm (x, y))) ^ 2 := by
    have h1 : normL2DiskSq ψ = ∫ z : Space2, (ψ z) ^ 2 := by
      unfold normL2DiskSq
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hzero_out z hz]
    have h2 : (∫ z : Space2, (ψ z) ^ 2) = ∫ p : ℝ × ℝ, (ψ (space2EquivProd.symm p)) ^ 2 := by
      simpa using (space2EquivProd_measurePreserving.symm.integral_comp'
        (g := fun z : Space2 => (ψ z) ^ 2)).symm
    have h3 : (∫ p in Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1, (ψ (space2EquivProd.symm p)) ^ 2) =
        ∫ p : ℝ × ℝ, (ψ (space2EquivProd.symm p)) ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
      have hnot : space2EquivProd.symm p ∉ Disk := by
        intro hmem
        change space2EquivProd.symm p 0 ^ 2 + space2EquivProd.symm p 1 ^ 2 < 1 at hmem
        rw [(space2EquivProd_symm_apply p.1 p.2).1, (space2EquivProd_symm_apply p.1 p.2).2] at hmem
        have h1 : -1 < p.1 ∧ p.1 < 1 := ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩
        have h2 : -1 < p.2 ∧ p.2 < 1 := ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩
        exact hp ⟨⟨h1.1, le_of_lt h1.2⟩, ⟨h2.1, le_of_lt h2.2⟩⟩
      simp [hzero_out _ hnot]
    rw [h1, h2, ← h3, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hbox_prod_ψ]
    simp_rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hbox_rhs : (∫ z in Disk, (partial2 0 ψ z) ^ 2) =
      ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, (partial2 0 ψ (space2EquivProd.symm (x, y))) ^ 2 := by
    have h1 : (∫ z in Disk, (partial2 0 ψ z) ^ 2) = ∫ z : Space2, (partial2 0 ψ z) ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hderiv_zero_out z hz]
    have h2 : (∫ z : Space2, (partial2 0 ψ z) ^ 2) =
        ∫ p : ℝ × ℝ, (partial2 0 ψ (space2EquivProd.symm p)) ^ 2 := by
      simpa using (space2EquivProd_measurePreserving.symm.integral_comp'
        (g := fun z : Space2 => (partial2 0 ψ z) ^ 2)).symm
    have h3 : (∫ p in Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1,
          (partial2 0 ψ (space2EquivProd.symm p)) ^ 2) =
        ∫ p : ℝ × ℝ, (partial2 0 ψ (space2EquivProd.symm p)) ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
      have hnot : space2EquivProd.symm p ∉ Disk := by
        intro hmem
        change space2EquivProd.symm p 0 ^ 2 + space2EquivProd.symm p 1 ^ 2 < 1 at hmem
        rw [(space2EquivProd_symm_apply p.1 p.2).1, (space2EquivProd_symm_apply p.1 p.2).2] at hmem
        have h1 : -1 < p.1 ∧ p.1 < 1 := ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩
        have h2 : -1 < p.2 ∧ p.2 < 1 := ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩
        exact hp ⟨⟨h1.1, le_of_lt h1.2⟩, ⟨h2.1, le_of_lt h2.2⟩⟩
      simp [hderiv_zero_out _ hnot]
    rw [h1, h2, ← h3, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hbox_prod_dψ]
    simp_rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint_y1 : IntervalIntegrable
      (fun y => ∫ x in (-1 : ℝ)..1, (ψ (space2EquivProd.symm (x, y))) ^ 2) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hbox_prod_ψ.integral_prod_right
  have hint_y2 : IntervalIntegrable
      (fun y => 4 * ∫ x in (-1 : ℝ)..1, (partial2 0 ψ (space2EquivProd.symm (x, y))) ^ 2) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hbox_prod_dψ.integral_prod_right.const_mul 4
  have hle1 : normL2DiskSq ψ ≤ 4 * ∫ z in Disk, (partial2 0 ψ z) ^ 2 := by
    rw [hbox_lhs, hbox_rhs, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num) hint_y1 hint_y2 (fun y _ => hline y)
  have hle2 : (∫ z in Disk, (partial2 0 ψ z) ^ 2) ≤ normGradL2DiskSq ψ := by
    unfold normGradL2DiskSq
    have hcont0 : Continuous (fun z => (partial2 0 ψ z) ^ 2) :=
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
    have hcont1 : Continuous (fun z => ‖partial2 0 ψ z‖ ^ 2 + ‖partial2 1 ψ z‖ ^ 2) :=
      (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).add
        (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)
    refine setIntegral_mono_on
      (hcont0.continuousOn.integrableOn_compact closedDisk_isCompact |>.mono_set disk_subset_closedDisk)
      (hcont1.continuousOn.integrableOn_compact closedDisk_isCompact |>.mono_set disk_subset_closedDisk)
      disk_isOpen.measurableSet (fun z _ => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (partial2 1 ψ z)]
  linarith

/-- The variational first Dirichlet eigenvalue `λ₁(𝔻)` of the unit disk is strictly positive. -/
theorem lambda1Disk_pos : 0 < lambda1Disk := by
  let b : ContDiffBump (0 : Space2) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb_sub : tsupport (b : Space2 → ℝ) ⊆ Disk := by
    rw [b.tsupport_eq, disk_eq_ball]
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    have hr : b.rOut = 1 / 2 := rfl
    rw [hr] at hx
    linarith
  have hb_pos : 0 < normL2DiskSq (b : Space2 → ℝ) := by
    unfold normL2DiskSq
    have hcont : Continuous (fun x : Space2 => ‖(b : Space2 → ℝ) x‖ ^ 2) :=
      b.continuous.norm.pow 2
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem disk_isOpen.measurableSet fun x _ => sq_nonneg _)
      (hcont.continuousOn.integrableOn_compact closedDisk_isCompact |>.mono_set disk_subset_closedDisk)]
    have hopen : IsOpen ((fun x : Space2 => ‖(b : Space2 → ℝ) x‖ ^ 2) ⁻¹' Set.Ioi 0 ∩ Disk) :=
      (isOpen_Ioi.preimage hcont).inter disk_isOpen
    have h0 : (0 : Space2) ∈ (fun x : Space2 => ‖(b : Space2 → ℝ) x‖ ^ 2) ⁻¹' Set.Ioi 0 ∩ Disk := by
      refine ⟨?_, ?_⟩
      · have h1 : (b : Space2 → ℝ) 0 = 1 :=
          b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))
        change 0 < ‖(b : Space2 → ℝ) 0‖ ^ 2
        rw [h1]; norm_num
      · rw [disk_eq_ball]; exact Metric.mem_ball_self zero_lt_one
    have hsub : ((fun x : Space2 => ‖(b : Space2 → ℝ) x‖ ^ 2) ⁻¹' Set.Ioi 0 ∩ Disk) ⊆
        Function.support (fun x : Space2 => ‖(b : Space2 → ℝ) x‖ ^ 2) ∩ Disk :=
      fun x hx => ⟨ne_of_gt hx.1, hx.2⟩
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨0, h0⟩) (measure_mono hsub)
  have hne : {q : ℝ | ∃ ψ : Space2 → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Disk ∧
      normL2DiskSq ψ ≠ 0 ∧ q = normGradL2DiskSq ψ / normL2DiskSq ψ}.Nonempty :=
    ⟨_, (b : Space2 → ℝ), b.contDiff, b.hasCompactSupport, hb_sub, ne_of_gt hb_pos, rfl⟩
  have hge : (1 / 4 : ℝ) ≤ lambda1Disk := by
    unfold lambda1Disk
    refine le_csInf hne ?_
    rintro q ⟨ψ, hψ, hcs, hsub, hnz, rfl⟩
    have hpos : 0 < normL2DiskSq ψ :=
      lt_of_le_of_ne (setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => sq_nonneg _) (Ne.symm hnz)
    rw [le_div_iff₀ hpos]
    linarith [disk_poincare_quarter hψ hcs hsub]
  linarith

/-- Scalar Dirichlet Poincaré inequality on the unit disk `𝔻`:
`λ₁(𝔻) ‖f‖_{L²(𝔻)}² ≤ ‖∇ f‖_{L²(𝔻)}²` for smooth `f` vanishing on `∂𝔻`. -/
theorem disk_poincare_scalar {f : Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f ClosedDisk)
    (hw : ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → f x = 0) :
    lambda1Disk * normL2DiskSq f ≤ normGradL2DiskSq f := by
  let η : ℝ → ℝ := Real.smoothTransition
  let radSq : Space2 → ℝ := fun x => x 0 ^ 2 + x 1 ^ 2
  have hradSq_cd : ContDiff ℝ ∞ radSq :=
    (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff).pow 2).add
      (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff).pow 2)
  let χ : ℕ → Space2 → ℝ := fun n x => η ((1 - radSq x) * ((n : ℝ) + 2) - 1)
  let φ : ℕ → Space2 → ℝ := fun n x => if x ∈ Disk then χ n x * f x else 0
  have hχ_cd : ∀ n : ℕ, ContDiff ℝ ∞ (χ n) := fun n =>
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub hradSq_cd).mul contDiff_const).sub contDiff_const)
  have hχ_zero : ∀ (n : ℕ) (x : Space2), 1 - 1 / ((n : ℝ) + 2) ≤ radSq x → χ n x = 0 := by
    intro n x hx
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : (1 - radSq x) * ((n : ℝ) + 2) - 1 ≤ 0 := by
      have h1 : 1 - radSq x ≤ 1 / ((n : ℝ) + 2) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hn)
      rw [one_div_mul_cancel (ne_of_gt hn)] at h2
      linarith
    exact Real.smoothTransition.zero_of_nonpos hle
  have hφ_test : ∀ n : ℕ, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Disk := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hsub : tsupport (φ n) ⊆ {x : Space2 | radSq x ≤ 1 - 1 / ((n : ℝ) + 2)} := by
      refine closure_minimal ?_ (isClosed_le hradSq_cd.continuous continuous_const)
      intro x hx
      rw [Function.mem_support] at hx
      change radSq x ≤ 1 - 1 / ((n : ℝ) + 2)
      by_contra hgt
      have hlt : 1 - 1 / ((n : ℝ) + 2) < radSq x := lt_of_not_ge hgt
      have h0 : χ n x = 0 := hχ_zero n x (le_of_lt hlt)
      by_cases hmem : x ∈ Disk <;> simp [φ, hmem, h0] at hx
    have hsub_disk : tsupport (φ n) ⊆ Disk := fun x hx => by
      have h1 : radSq x ≤ 1 - 1 / ((n : ℝ) + 2) := hsub hx
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      change radSq x < 1; linarith
    have hcd : ContDiff ℝ ∞ (φ n) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ Disk
      · have hopen := disk_isOpen.mem_nhds hx
        have hev : φ n =ᶠ[𝓝 x] fun y => χ n y * f y := by
          filter_upwards [hopen] with y hy using ite_eq_left_iff.mpr (fun h => False.elim (h hy))
        exact ((hχ_cd n).contDiffAt.mul
          (hf.contDiffAt (Filter.mem_of_superset hopen disk_subset_closedDisk))).congr_of_eventuallyEq hev
      · have hopen : IsOpen (tsupport (φ n))ᶜ := (isClosed_tsupport (φ n)).isOpen_compl
        have hx' : x ∈ (tsupport (φ n))ᶜ := fun hm => hx (hsub_disk hm)
        have hev : φ n =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hx'] with y hy
          by_contra hne
          exact hy (subset_tsupport (φ n) (Function.mem_support.mpr hne))
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hcs : HasCompactSupport (φ n) :=
      closedDisk_isCompact.of_isClosed_subset (isClosed_tsupport (φ n))
        (hsub_disk.trans disk_subset_closedDisk)
    exact ⟨hcd, hcs, hsub_disk⟩
  have hray : ∀ n : ℕ, lambda1Disk * normL2DiskSq (φ n) ≤ normGradL2DiskSq (φ n) := by
    intro n
    by_cases h0 : normL2DiskSq (φ n) = 0
    · rw [h0, mul_zero]
      exact setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    · have hpos : 0 < normL2DiskSq (φ n) :=
        lt_of_le_of_ne (setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => sq_nonneg _) (Ne.symm h0)
      have hmem : normGradL2DiskSq (φ n) / normL2DiskSq (φ n) ∈
          {q : ℝ | ∃ ψ : Space2 → ℝ,
            ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Disk ∧
            normL2DiskSq ψ ≠ 0 ∧ q = normGradL2DiskSq ψ / normL2DiskSq ψ} :=
        ⟨φ n, (hφ_test n).1, (hφ_test n).2.1, (hφ_test n).2.2, h0, rfl⟩
      have hbdd : BddBelow {q : ℝ | ∃ ψ : Space2 → ℝ,
          ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Disk ∧
          normL2DiskSq ψ ≠ 0 ∧ q = normGradL2DiskSq ψ / normL2DiskSq ψ} :=
        ⟨0, by
          rintro q ⟨ψ, _, _, _, _, rfl⟩
          exact div_nonneg
            (setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
            (setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => sq_nonneg _)⟩
      have hle : lambda1Disk ≤ normGradL2DiskSq (φ n) / normL2DiskSq (φ n) := csInf_le hbdd hmem
      exact (le_div_iff₀ hpos).mp hle
  obtain ⟨Mf0, hMf0⟩ := closedDisk_isCompact.exists_bound_of_continuousOn hf.continuousOn
  set Mf : ℝ := max Mf0 0
  have hMf : ∀ x ∈ ClosedDisk, ‖f x‖ ≤ Mf := fun x hx => le_trans (hMf0 x hx) (le_max_left _ _)
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hf'_cont : ContinuousOn (fderivWithin ℝ f ClosedDisk) ClosedDisk :=
    (hf.fderivWithin closedDisk_uniqueDiffOn (m := ∞) (by simp)).continuousOn
  obtain ⟨Mg0, hMg0⟩ := closedDisk_isCompact.exists_bound_of_continuousOn hf'_cont
  set Mg : ℝ := max Mg0 0
  have hMg : ∀ x ∈ ClosedDisk, ‖fderivWithin ℝ f ClosedDisk x‖ ≤ Mg := fun x hx =>
    le_trans (hMg0 x hx) (le_max_left _ _)
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hη'_cs : HasCompactSupport (deriv η) := by
    have hsub : tsupport (deriv η) ⊆ Set.Icc (0 : ℝ) 1 := by
      refine closure_minimal ?_ isClosed_Icc
      intro t ht
      rw [Function.mem_support] at ht
      constructor
      · by_contra hlt
        have hlt' : t < 0 := lt_of_not_ge hlt
        have hev : η =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt'] with s hs using
            Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const] at ht; exact ht rfl
      · by_contra hgt
        have hgt' : 1 < t := lt_of_not_ge hgt
        have hev : η =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt'] with s hs using
            Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const] at ht; exact ht rfl
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub
  obtain ⟨Mη0, hMη0⟩ := hη'_cs.exists_bound_of_continuous
    ((Real.smoothTransition.contDiff (n := (1 : ℕ))).continuous_deriv (by norm_num))
  set Mη : ℝ := max Mη0 0
  have hMη : ∀ t, ‖deriv η t‖ ≤ Mη := fun t => le_trans (hMη0 t) (le_max_left _ _)
  have hMη_nn : 0 ≤ Mη := le_max_right _ _
  have hf_bdry : ∀ x ∈ Disk, x ≠ 0 → |f x| ≤ Mg * (1 - radSq x) := by
    intro x hx hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnx1 : ‖x‖ < 1 := (mem_disk_iff_norm_lt_one x).mp hx
    let y : Space2 := (‖x‖⁻¹) • x
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ (ne_of_gt hnx)]
    have hy_mem : y ∈ ClosedDisk := (mem_closedDisk_iff_norm_le_one y).mpr (le_of_eq hy_norm)
    have hy_sq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq y
      rw [Fin.sum_univ_two, hy_norm, one_pow] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hfy : f y = 0 := hw y hy_sq
    have hconv : Convex ℝ ClosedDisk := by rw [closedDisk_eq_closedBall]; exact convex_closedBall 0 1
    have hdiff : ∀ z ∈ ClosedDisk, DifferentiableWithinAt ℝ f ClosedDisk z := fun z hz =>
      (hf.differentiableOn (by simp)) z hz
    have hmvt := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff
      (fun z hz => hMg z hz) hy_mem (disk_subset_closedDisk hx)
    rw [hfy, sub_zero, Real.norm_eq_abs] at hmvt
    have hdist : ‖x - y‖ = 1 - ‖x‖ := by
      have : x - y = (1 - ‖x‖⁻¹) • x := by dsimp only [y]; module
      rw [this, norm_smul, Real.norm_eq_abs]
      have hneg : 1 - ‖x‖⁻¹ ≤ 0 := by
        have : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hnx).mpr (le_of_lt hnx1)
        linarith
      rw [abs_of_nonpos hneg]
      field_simp [ne_of_gt hnx]
      ring
    rw [hdist] at hmvt
    have hsq : radSq x = ‖x‖ ^ 2 := by
      have := EuclideanSpace.norm_sq_eq x
      rw [Fin.sum_univ_two] at this
      simpa [radSq, Real.norm_eq_abs, sq_abs] using this.symm
    have h1 : 1 - ‖x‖ ≤ 1 - radSq x := by rw [hsq]; nlinarith [norm_nonneg x]
    exact hmvt.trans (mul_le_mul_of_nonneg_left h1 hMg_nn)
  have hlim_L2 : Tendsto (fun n : ℕ => normL2DiskSq (φ n)) atTop (𝓝 (normL2DiskSq f)) := by
    unfold normL2DiskSq
    refine tendsto_integral_of_dominated_convergence (fun _ => Mf ^ 2) ?_ ?_ ?_ ?_
    · intro n
      exact ((hφ_test n).1.continuous.norm.pow 2).aestronglyMeasurable
    · exact integrableOn_const (by rw [disk_eq_ball]; exact measure_ball_lt_top.ne)
    · intro n
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [φ]; rw [ite_eq_left_iff.mpr (fun h => False.elim (h hx)), Real.norm_eq_abs, abs_mul]
      have h01 : 0 ≤ χ n x ∧ χ n x ≤ 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hfx : |f x| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf x (disk_subset_closedDisk hx)
      have hprod : |χ n x| * |f x| ≤ Mf := by
        rw [abs_of_nonneg h01.1]; nlinarith
      exact pow_le_pow_left₀ (by positivity) hprod 2
    · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have hpos : 0 < 1 - radSq x := sub_pos.mpr hx
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - radSq x))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hn' : 2 / (1 - radSq x) < (n : ℝ) + 2 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hge1 : 1 ≤ (1 - radSq x) * ((n : ℝ) + 2) - 1 := by
        have := (div_lt_iff₀ hpos).mp hn'
        linarith
      dsimp only [φ, χ, η]
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hx)), Real.smoothTransition.one_of_one_le hge1, one_mul]
  let Bgrad : ℝ := 2 * ((4 * Mη * (Mf + Mg) + Mg) ^ 2)
  have hlim_Grad : Tendsto (fun n : ℕ => normGradL2DiskSq (φ n)) atTop (𝓝 (normGradL2DiskSq f)) := by
    unfold normGradL2DiskSq
    refine tendsto_integral_of_dominated_convergence (fun _ => Bgrad) ?_ ?_ ?_ ?_
    · intro n
      have hc0 : Continuous (fun x => ‖partial2 0 (φ n) x‖ ^ 2) :=
        (((hφ_test n).1.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
      have hc1 : Continuous (fun x => ‖partial2 1 (φ n) x‖ ^ 2) :=
        (((hφ_test n).1.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
      exact (hc0.add hc1).aestronglyMeasurable
    · exact integrableOn_const (by rw [disk_eq_ball]; exact measure_ball_lt_top.ne)
    · intro n
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hpart_le : ∀ i : Fin 2, ‖partial2 i (φ n) x‖ ≤ 4 * Mη * (Mf + Mg) + Mg := by
        intro i
        have hopen := disk_isOpen.mem_nhds hx
        have hev : φ n =ᶠ[𝓝 x] fun y => χ n y * f y := by
          filter_upwards [hopen] with y hy using ite_eq_left_iff.mpr (fun h => False.elim (h hy))
        have hdχ := ((hχ_cd n).differentiable (by simp) x).hasFDerivAt
        have hdf := ((hf.contDiffAt (Filter.mem_of_superset hopen disk_subset_closedDisk)).differentiableAt (by simp)).hasFDerivAt
        have hprod : partial2 i (φ n) x = χ n x * partial2 i f x + partial2 i (χ n) x * f x := by
          unfold partial2
          rw [hev.fderiv_eq, show (fun y => χ n y * f y) = χ n * f from rfl, (hdχ.mul hdf).fderiv]
          simp [mul_comm]
        rw [hprod]
        have hterm1 : ‖χ n x * partial2 i f x‖ ≤ Mg := by
          have h01 : 0 ≤ χ n x ∧ χ n x ≤ 1 :=
            ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
          have hfp : ‖partial2 i f x‖ ≤ Mg := by
            unfold partial2
            have heq : fderiv ℝ f x = fderivWithin ℝ f ClosedDisk x :=
              (fderivWithin_of_mem_nhds (Filter.mem_of_superset hopen disk_subset_closedDisk)).symm
            rw [heq]
            calc ‖fderivWithin ℝ f ClosedDisk x (EuclideanSpace.single i (1 : ℝ))‖
                ≤ ‖fderivWithin ℝ f ClosedDisk x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ Mg * 1 := by
                  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
                  rw [h1]; exact mul_le_mul_of_nonneg_right (hMg x (disk_subset_closedDisk hx)) zero_le_one
              _ = Mg := mul_one Mg
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h01.1]
          rw [Real.norm_eq_abs] at hfp
          nlinarith [abs_nonneg (partial2 i f x)]
        have hterm2 : ‖partial2 i (χ n) x * f x‖ ≤ 4 * Mη * (Mf + Mg) := by
          let t : ℝ := (1 - radSq x) * ((n : ℝ) + 2) - 1
          have hderiv_χ : partial2 i (χ n) x = deriv η t * (-2 * x i * ((n : ℝ) + 2)) := by
            have hrad : ∀ s : ℝ, radSq (x + s • EuclideanSpace.single i (1 : ℝ)) =
                radSq x + 2 * x i * s + s ^ 2 := by
              intro s
              fin_cases i <;> simp [radSq] <;> ring
            have hd_arg : HasDerivAt
                (fun s : ℝ => (1 - radSq (x + s • EuclideanSpace.single i (1 : ℝ))) * ((n : ℝ) + 2) - 1)
                (-2 * x i * ((n : ℝ) + 2)) 0 := by
              simp_rw [hrad]
              have h1 := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
                (((hasDerivAt_const (0 : ℝ) (radSq x)).add
                  ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x i))).add
                  (hasDerivAt_pow 2 (0 : ℝ)))).mul_const ((n : ℝ) + 2)).sub_const (1 : ℝ)
              convert h1 using 1
              norm_num; ring
            have hcomp : HasDerivAt
                (fun s : ℝ => η ((1 - radSq (x + s • EuclideanSpace.single i (1 : ℝ))) * ((n : ℝ) + 2) - 1))
                (deriv η t * (-2 * x i * ((n : ℝ) + 2))) 0 := by
              have hηd : HasDerivAt η (deriv η t) t :=
                ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable (by norm_num) t).hasDerivAt
              have harg0 : (1 - radSq (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) * ((n : ℝ) + 2) - 1 = t := by
                simp [t]
              rw [← harg0] at hηd
              have hcomp0 := hηd.comp (0 : ℝ) hd_arg
              rw [harg0] at hcomp0
              exact hcomp0
            have hline : HasDerivAt (fun s : ℝ => χ n (x + s • EuclideanSpace.single i (1 : ℝ)))
                (partial2 i (χ n) x) 0 := by
              have haff : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single i (1 : ℝ))
                  (EuclideanSpace.single i (1 : ℝ)) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
              have h0 : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
              have hfx : HasFDerivAt (χ n) (fderiv ℝ (χ n) x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
                rw [h0]; exact hdχ
              exact hfx.comp_hasDerivAt (0 : ℝ) haff
            exact hline.unique hcomp
          rw [hderiv_χ, Real.norm_eq_abs, abs_mul, abs_mul]
          by_cases ht : deriv η t = 0
          · simp [ht]; positivity
          · have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
              constructor
              · by_contra hlt
                have hlt' : t < 0 := lt_of_not_ge hlt
                have hev : η =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
                  filter_upwards [isOpen_Iio.mem_nhds hlt'] with s hs using
                    Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
                rw [hev.deriv_eq, deriv_const] at ht; exact ht rfl
              · by_contra hgt
                have hgt' : 1 < t := lt_of_not_ge hgt
                have hev : η =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
                  filter_upwards [isOpen_Ioi.mem_nhds hgt'] with s hs using
                    Real.smoothTransition.one_of_one_le (le_of_lt hs)
                rw [hev.deriv_eq, deriv_const] at ht; exact ht rfl
            have hrad_le : 1 - radSq x ≤ 2 / ((n : ℝ) + 2) := by
              have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
              rw [le_div_iff₀ hn]
              dsimp only [t] at ht_mem
              linarith [ht_mem.2]
            have hxi : |x i| ≤ 1 := by
              have hsq : x i ^ 2 ≤ radSq x := by fin_cases i <;> simp [radSq] <;> positivity
              have : x i ^ 2 ≤ 1 := le_trans hsq (le_of_lt hx)
              nlinarith [sq_abs (x i), abs_nonneg (x i)]
            have hη_le : |deriv η t| ≤ Mη := by simpa [Real.norm_eq_abs] using hMη t
            have hfx_le : |f x| ≤ (Mf + Mg) * (2 / ((n : ℝ) + 2)) := by
              by_cases hx0 : x = 0
              · subst hx0
                have hrad0 : radSq 0 = 0 := by simp [radSq]
                have hn2 : (n : ℝ) + 2 ≤ 2 := by
                  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                  rw [hrad0, sub_zero, le_div_iff₀ hn] at hrad_le
                  linarith
                have h1 : (1 : ℝ) ≤ 2 / ((n : ℝ) + 2) := by
                  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                  rw [le_div_iff₀ hn]; linarith
                have hfx0 : |f 0| ≤ Mf := by
                  simpa [Real.norm_eq_abs] using hMf 0 (disk_subset_closedDisk hx)
                nlinarith [hMf_nn, hMg_nn]
              · calc |f x| ≤ Mg * (1 - radSq x) := hf_bdry x hx hx0
                  _ ≤ (Mf + Mg) * (2 / ((n : ℝ) + 2)) := by
                      have : 0 ≤ 1 - radSq x := sub_nonneg.mpr (le_of_lt hx)
                      nlinarith [hMf_nn, hMg_nn]
            have hmid : |-2 * x i * ((n : ℝ) + 2)| ≤ 2 * ((n : ℝ) + 2) := by
              have hn : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
              rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg hn]
              nlinarith
            have hn_ne : ((n : ℝ) + 2) ≠ 0 := by positivity
            calc |deriv η t| * |-2 * x i * ((n : ℝ) + 2)| * |f x|
                ≤ Mη * (2 * ((n : ℝ) + 2)) * ((Mf + Mg) * (2 / ((n : ℝ) + 2))) := by
                  have hnn1 : 0 ≤ |-2 * x i * ((n : ℝ) + 2)| := abs_nonneg _
                  have hnn2 : 0 ≤ 2 * ((n : ℝ) + 2) := by positivity
                  gcongr
              _ = 4 * Mη * (Mf + Mg) := by field_simp [hn_ne]; ring
        calc ‖χ n x * partial2 i f x + partial2 i (χ n) x * f x‖
            ≤ ‖χ n x * partial2 i f x‖ + ‖partial2 i (χ n) x * f x‖ := norm_add_le _ _
          _ ≤ Mg + 4 * Mη * (Mf + Mg) := add_le_add hterm1 hterm2
          _ = 4 * Mη * (Mf + Mg) + Mg := by ring
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (hpart_le 0) 2
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpart_le 1) 2
      dsimp only [Bgrad]
      linarith
    · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have hpos : 0 < 1 - radSq x := sub_pos.mpr hx
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - radSq x))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hn' : 2 / (1 - radSq x) < (n : ℝ) + 2 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hgt1 : 1 < (1 - radSq x) * ((n : ℝ) + 2) - 1 := by
        have := (div_lt_iff₀ hpos).mp hn'
        linarith
      have hopen_nbhd : IsOpen {y : Space2 | y ∈ Disk ∧ 1 < (1 - radSq y) * ((n : ℝ) + 2) - 1} :=
        disk_isOpen.inter (isOpen_lt continuous_const
          (((continuous_const.sub hradSq_cd.continuous).mul continuous_const).sub continuous_const))
      have hev : φ n =ᶠ[𝓝 x] f := by
        filter_upwards [hopen_nbhd.mem_nhds ⟨hx, hgt1⟩] with y hy
        dsimp only [φ, χ, η]
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h hy.1)),
          Real.smoothTransition.one_of_one_le (le_of_lt hy.2), one_mul]
      simp only [partial2, hev.fderiv_eq]
  exact le_of_tendsto_of_tendsto (hlim_L2.const_mul lambda1Disk) hlim_Grad
    (Eventually.of_forall hray)

/-- Vector-valued 2D Dirichlet Poincaré inequality on the unit disk `𝔻`:
`λ₁(𝔻) ‖u‖_{L²(𝔻)}² ≤ ‖∇ u‖_{L²(𝔻)}²` for smooth `u : 𝔻 → ℝ²` vanishing on `∂𝔻`. -/
theorem disk_poincare_vec {u : Space2 → Space2} (hu : ContDiffOn ℝ ∞ u ClosedDisk)
    (hw : ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → u x = 0) :
    lambda1Disk * normL2DiskSq u ≤ normGradL2DiskSq u := by
  have hc (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => u x j) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  have hwj (j : Fin 2) : ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → u x j = 0 := fun x hx => by
    rw [hw x hx]; rfl
  have hp0 := disk_poincare_scalar (hc 0) (hwj 0)
  have hp1 := disk_poincare_scalar (hc 1) (hwj 1)
  have hL2 : normL2DiskSq u = normL2DiskSq (fun x => u x 0) + normL2DiskSq (fun x => u x 1) := by
    unfold normL2DiskSq
    have hi0 : IntegrableOn (fun x => ‖u x 0‖ ^ 2) Disk :=
      ((hc 0).continuousOn.norm.pow 2).integrableOn_compact closedDisk_isCompact |>.mono_set disk_subset_closedDisk
    have hi1 : IntegrableOn (fun x => ‖u x 1‖ ^ 2) Disk :=
      ((hc 1).continuousOn.norm.pow 2).integrableOn_compact closedDisk_isCompact |>.mono_set disk_subset_closedDisk
    rw [← integral_add hi0 hi1]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hpart_int (j i : Fin 2) : IntegrableOn (fun x => ‖partial2 i (fun y => u y j) x‖ ^ 2) Disk := by
    have hfd := ((hc j).fderivWithin closedDisk_uniqueDiffOn (m := ∞) (by simp)).continuousOn
    have hint : IntegrableOn (fun x => ‖fderivWithin ℝ (fun y => u y j) ClosedDisk x
        (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) Disk :=
      (((hfd.clm_apply continuousOn_const).norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact).mono_set
        disk_subset_closedDisk
    refine hint.congr_fun (fun x hx => ?_) disk_isOpen.measurableSet
    have heq : fderivWithin ℝ (fun y => u y j) ClosedDisk x = fderiv ℝ (fun y => u y j) x :=
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_subset_closedDisk)
    simp [partial2, heq]
  have hGrad : normGradL2DiskSq u =
      normGradL2DiskSq (fun x => u x 0) + normGradL2DiskSq (fun x => u x 1) := by
    unfold normGradL2DiskSq
    have hsum0 : IntegrableOn (fun x => ‖partial2 0 (fun y => u y 0) x‖ ^ 2 +
        ‖partial2 1 (fun y => u y 0) x‖ ^ 2) Disk := (hpart_int 0 0).add (hpart_int 0 1)
    have hsum1 : IntegrableOn (fun x => ‖partial2 0 (fun y => u y 1) x‖ ^ 2 +
        ‖partial2 1 (fun y => u y 1) x‖ ^ 2) Disk := (hpart_int 1 0).add (hpart_int 1 1)
    rw [← integral_add hsum0 hsum1]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => ?_
    have hdu := ((hu.contDiffAt (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_subset_closedDisk)).differentiableAt (by simp)).hasFDerivAt
    have hcomp (i j : Fin 2) : partial2 i u x j = partial2 i (fun y => u y j) x := by
      unfold partial2
      have h := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp x hdu).fderiv
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) h.symm
    have hsq0 : ‖partial2 0 u x‖ ^ 2 = ‖partial2 0 (fun y => u y 0) x‖ ^ 2 + ‖partial2 0 (fun y => u y 1) x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hcomp 0 0, hcomp 0 1]
    have hsq1 : ‖partial2 1 u x‖ ^ 2 = ‖partial2 1 (fun y => u y 0) x‖ ^ 2 + ‖partial2 1 (fun y => u y 1) x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hcomp 1 0, hcomp 1 1]
    linarith
  rw [hL2, hGrad]
  linarith

end PipeRadialGrowth
