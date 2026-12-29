-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipeRadialGrowth.Defs.Core
public import PipeRadialGrowth.Proofs.RadialCore
public import PipeRadialGrowth.Proofs.VorticityAndAdjoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Section 3: Phase-conjugated expansion `(3.1)`–`(3.3)` and proof of Theorem 1.1
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

noncomputable section

namespace PipeRadialGrowth

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

private lemma smooth_ofReal : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff

attribute [local fun_prop] smooth_ofReal

private lemma smooth_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  apply ContDiff.deriv'
  exact hf.of_le (by simp)

private lemma smooth_radial {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : X × ℝ => deriv (f p.1) p.2) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (by simp)
  have he : (fun p : X × ℝ => deriv (f p.1) p.2) =
      fun p => fderiv ℝ (Function.uncurry f) p (0, 1) := by
    funext p
    have hi : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact (((hf.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt
      p.2 hi).deriv
  rw [he]
  exact hd.clm_apply contDiff_const

private lemma cubeRoot_pos {ν : ℝ} (hν : 0 < ν) :
    0 < ν ^ (1 / 3 : ℝ) :=
  Real.rpow_pos_of_pos hν _

private lemma cubeRoot_le_one {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1) :
    ν ^ (1 / 3 : ℝ) ≤ 1 :=
  Real.rpow_le_one hν.le hν' (by norm_num)

private lemma cubeRoot_cube {ν : ℝ} (hν : 0 < ν) :
    (ν ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = ν := by
  rw [← Real.rpow_mul_natCast hν.le]
  norm_num

private lemma compact_abs_bound {K : Set ℝ} (hK : IsCompact K) :
    ∃ M > 0, ∀ k ∈ K, |k| ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun k : ℝ => k) continuous_id.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro k hk
  simpa only [Real.norm_eq_abs] using (hM k hk).trans (le_max_left M 1)

private lemma core_zero_off {ψ : ℝ → ℂ} {r : ℝ}
    (hr : r ∉ tsupport ψ) : ψ r = 0 := by
  by_contra h
  exact hr (subset_closure (show r ∈ Function.support ψ from h))

private lemma supp_of_zero_off {ψ f : ℝ → ℂ}
    (hf : ∀ r, r ∉ tsupport ψ → f r = 0) :
    tsupport f ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro r hr
  by_contra h
  exact hr (hf r h)

private lemma core_of_supp {ψ f : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ tsupport ψ) :
    IsRadialCore f := by
  exact ⟨hf, hψ.2.1.of_isClosed_subset (isClosed_tsupport f) hs,
    hs.trans hψ.2.2⟩

private lemma deriv_zero_off {ψ f : ℝ → ℂ}
    (hf : ∀ r, r ∉ tsupport ψ → f r = 0) {r : ℝ}
    (hr : r ∉ tsupport ψ) : deriv f r = 0 := by
  have he : f =ᶠ[𝓝 r] fun _ => (0 : ℂ) := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hr] with y hy
    exact hf y hy
  rw [he.deriv_eq]
  simp

private lemma coeffA_initial (k : ℝ) (ψ : ℝ → ℂ) (j : ℕ) (r : ℝ) :
    coeffA k ψ j 0 r = if j = 0 then ψ r else 0 := by
  cases j with
  | zero => simp [coeffA]
  | succ j =>
    cases j with
    | zero => simp [coeffA]
    | succ j => simp [coeffA]

private lemma approxP_initial (k h : ℝ) (ψ : ℝ → ℂ) (N : ℕ) (r : ℝ) :
    approxP k h ψ N 0 r = ψ r := by
  simp [approxP, coeffA_initial, Finset.sum_ite_eq', Finset.mem_range]

private lemma coeffA_zero_off (k : ℝ) (ψ : ℝ → ℂ) (j : ℕ) :
    ∀ s r, r ∉ tsupport ψ → coeffA k ψ j s r = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro s r hr
    have hD : ∀ i < j, ∀ t, radDk k (coeffA k ψ i t) r = 0 := by
      intro i hi t
      have hz : ∀ y, y ∉ tsupport ψ → coeffA k ψ i t y = 0 :=
        ih i hi t
      have hz' : ∀ y, y ∉ tsupport ψ → deriv (coeffA k ψ i t) y = 0 :=
        fun _ hy => deriv_zero_off hz hy
      simp [radDk, hz r hr, hz' r hr, deriv_zero_off hz' hr]
    have hF : ∀ i < j, ∀ t, radFk k (coeffA k ψ i t) r = 0 := by
      intro i hi t
      have hz : ∀ y, y ∉ tsupport ψ → coeffA k ψ i t y = 0 :=
        ih i hi t
      simp [radFk, hz r hr, deriv_zero_off hz hr]
    cases j with
    | zero => simp [coeffA, core_zero_off hr]
    | succ j =>
      cases j with
      | zero =>
        have hf := hF 0 (by omega)
        rw [coeffA]
        simp only [hf, mul_zero]
        simp
      | succ j =>
        have hf := hF (j + 1) (by omega)
        have hd := hD j (by omega)
        rw [coeffA]
        simp only [hf, hd, mul_zero, add_zero]
        simp

private lemma coeffA_support (k : ℝ) (ψ : ℝ → ℂ) (j : ℕ) (s : ℝ) :
    tsupport (coeffA k ψ j s) ⊆ tsupport ψ :=
  supp_of_zero_off (coeffA_zero_off k ψ j s)

private lemma approxP_support (k h : ℝ) (ψ : ℝ → ℂ) (N : ℕ) (τ : ℝ) :
    tsupport (approxP k h ψ N τ) ⊆ tsupport ψ := by
  apply supp_of_zero_off
  intro r hr
  have hz : ∀ j, coeffA k ψ j (h * τ) r = 0 :=
    fun j => coeffA_zero_off k ψ j _ _ hr
  simp [approxP, hz]

private lemma cutoff_approxP {ψ : ℝ → ℂ} {ζ : ℝ → ℝ}
    (hζ : ∃ U : Set ℝ, IsOpen U ∧ tsupport ψ ⊆ U ∧ ∀ r ∈ U, ζ r = 1)
    (k h : ℝ) (N : ℕ) (τ r : ℝ) :
    (ζ r : ℂ) * approxP k h ψ N τ r = approxP k h ψ N τ r := by
  obtain ⟨U, _, hU, hone⟩ := hζ
  by_cases hr : r ∈ tsupport ψ
  · simp [hone r (hU hr)]
  · have hz : approxP k h ψ N τ r = 0 := by
      apply core_zero_off
      exact fun hm => hr (approxP_support k h ψ N τ hm)
    simp [hz]

private lemma core_inner_interval {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) :
    ∃ δ > 0, δ < 1 / 2 ∧ tsupport ψ ⊆ Set.Icc δ (1 - δ) := by
  by_cases he : (tsupport ψ).Nonempty
  · obtain ⟨x, hx, hxmin⟩ :=
      hψ.2.1.exists_isMinOn he continuous_id.continuousOn
    obtain ⟨y, hy, hymax⟩ :=
      hψ.2.1.exists_isMaxOn he continuous_id.continuousOn
    have hx0 := (hψ.2.2 hx).1
    have hy1 := (hψ.2.2 hy).2
    let δ := min (1 / 4 : ℝ) (min x (1 - y))
    have hδ : 0 < δ :=
      lt_min (by norm_num) (lt_min hx0 (by linarith))
    have hδx : δ ≤ x := (min_le_right _ _).trans (min_le_left _ _)
    have hδy : δ ≤ 1 - y := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, hδ, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    intro r hr
    have hxr : x ≤ r := hxmin hr
    have hry : r ≤ y := hymax hr
    exact ⟨hδx.trans hxr, by linarith⟩
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    intro r hr
    exact (he ⟨r, hr⟩).elim

private lemma approxP_inner_interval {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k h : ℝ) (N : ℕ) :
    ∃ δ > 0, δ < 1 / 2 ∧ ∀ τ ≥ 0,
      tsupport (approxP k h ψ N τ) ⊆ Set.Icc δ (1 - δ) := by
  obtain ⟨δ, hδ, hδ', hs⟩ := core_inner_interval hψ
  exact ⟨δ, hδ, hδ', fun τ _ => (approxP_support k h ψ N τ).trans hs⟩

private inductive Damped (ψ : ℝ → ℂ) : (ℝ → ℝ → ℝ → ℂ) → Prop where
  | mono (n : ℕ) (c : ℝ → ℝ → ℂ)
      (hc : ContDiff ℝ ∞ (Function.uncurry c))
      (hz : ∀ k r, r ∉ tsupport ψ → c k r = 0) :
      Damped ψ (fun k s r => (expFactor k s r : ℂ) * ((s : ℂ) ^ n * c k r))
  | add {f g : ℝ → ℝ → ℝ → ℂ} (hf : Damped ψ f) (hg : Damped ψ g) :
      Damped ψ (fun k s r => f k s r + g k s r)

private lemma damped_eq {ψ : ℝ → ℂ} {f g : ℝ → ℝ → ℝ → ℂ}
    (hg : Damped ψ g) (he : ∀ k s r, f k s r = g k s r) :
    Damped ψ f := by
  have h : f = g := funext fun k => funext fun s => funext fun r => he k s r
  rw [h]
  exact hg

private lemma damped_zero (ψ : ℝ → ℂ) : Damped ψ (fun _ _ _ => 0) := by
  refine damped_eq (.mono 0 (fun _ _ => 0) contDiff_const
    (fun _ _ _ => rfl)) ?_
  intros
  simp

private lemma damped_smooth {ψ : ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ}
    (hf : Damped ψ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) := by
  induction hf with
  | mono n c hc hz =>
    apply ContDiff.mul
    · unfold expFactor radBaseB'
      fun_prop
    · apply ContDiff.mul
      · fun_prop
      · exact hc.comp
          (show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.2)) by fun_prop)
  | add hf hg ihf ihg => exact ihf.add ihg

private lemma damped_slice {ψ : ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ}
    (hf : Damped ψ f) (k s : ℝ) : ContDiff ℝ ∞ (f k s) :=
  (damped_smooth hf).comp
    (show ContDiff ℝ ∞ (fun r : ℝ => (k, s, r)) by fun_prop)

private lemma damped_time {ψ : ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ}
    (hf : Damped ψ f) (k r : ℝ) : Continuous (fun s => f k s r) :=
  (damped_smooth hf).continuous.comp
    (show Continuous (fun s : ℝ => (k, s, r)) by fun_prop)

private lemma damped_zero_off {ψ : ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ}
    (hf : Damped ψ f) (k s r : ℝ) (hr : r ∉ tsupport ψ) :
    f k s r = 0 := by
  induction hf with
  | mono n c hc hz => simp [hz k r hr]
  | add hf hg ihf ihg => simp [ihf, ihg]

private lemma smooth_supported_mul {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {c b : ℝ → ℝ → ℂ}
    (hc : ContDiff ℝ ∞ (Function.uncurry c))
    (hz : ∀ k r, r ∉ tsupport ψ → c k r = 0)
    (hb : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry b) p) :
    ContDiff ℝ ∞ (Function.uncurry (fun k r => b k r * c k r)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 = 0
  · have h0 : p.2 ∉ tsupport ψ := by
      rw [hp]
      exact fun hm => lt_irrefl _ (hψ.2.2 hm).1
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.continuousAt (x := p))
      ((isClosed_tsupport ψ).isOpen_compl.mem_nhds h0)] with q hq
    change b q.1 q.2 * c q.1 q.2 = 0
    rw [hz q.1 q.2 hq, mul_zero]
  · exact (hb p hp).mul hc.contDiffAt

private lemma damped_scale {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {f : ℝ → ℝ → ℝ → ℂ} (hf : Damped ψ f) (d : ℕ) (b : ℝ → ℝ → ℂ)
    (hb : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry b) p) :
    Damped ψ (fun k s r => (s : ℂ) ^ d * b k r * f k s r) := by
  induction hf with
  | mono n c hc hz =>
    refine damped_eq (.mono (d + n) (fun k r => b k r * c k r)
      (smooth_supported_mul hψ hc hz hb) ?_) ?_
    · intro k r hr
      simp [hz k r hr]
    · intro k s r
      rw [pow_add]
      ring
  | add hf hg ihf ihg =>
    refine damped_eq (.add ihf ihg) ?_
    intro k s r
    ring

private lemma damped_mul {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {f : ℝ → ℝ → ℝ → ℂ} (hf : Damped ψ f) (b : ℝ → ℝ → ℂ)
    (hb : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry b) p) :
    Damped ψ (fun k s r => b k r * f k s r) := by
  simpa only [pow_zero, one_mul] using damped_scale hψ hf 0 b hb

private lemma expFactor_radial (k s r : ℝ) :
    HasDerivAt (fun y => expFactor k s y)
      (expFactor k s r * (s ^ 3 *
        (-(2 * radBaseB' k r * radBaseB'' k / 3)))) r := by
  have hb : HasDerivAt (radBaseB' k) (radBaseB'' k) r := by
    unfold radBaseB' radBaseB''
    simpa using (hasDerivAt_id' r).const_mul (-2 * k)
  unfold expFactor
  convert ((((hb.pow 2).const_mul (s ^ 3)).div_const 3).neg.exp) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

private lemma damped_deriv {ψ : ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ}
    (hf : Damped ψ f) :
    Damped ψ (fun k s r => deriv (f k s) r) := by
  induction hf with
  | mono n c hc hz =>
    let b : ℝ → ℝ → ℂ := fun k r =>
      ((-(2 * radBaseB' k r * radBaseB'' k / 3) : ℝ) : ℂ)
    have hb : ContDiff ℝ ∞ (Function.uncurry b) := by
      unfold b Function.uncurry radBaseB' radBaseB''
      fun_prop
    have hd : Damped ψ (fun k s r =>
        (expFactor k s r : ℂ) * ((s : ℂ) ^ n * deriv (c k) r)) :=
      .mono n (fun k r => deriv (c k) r) (smooth_radial hc)
        (fun k _ hr => deriv_zero_off (hz k) hr)
    have ht : Damped ψ (fun k s r =>
        (expFactor k s r : ℂ) * ((s : ℂ) ^ (n + 3) * (b k r * c k r))) :=
      .mono (n + 3) (fun k r => b k r * c k r) (hb.mul hc)
        (fun k r hr => by simp [hz k r hr])
    refine damped_eq (.add hd ht) ?_
    intro k s r
    have hck : ContDiff ℝ ∞ (c k) :=
      hc.comp (show ContDiff ℝ ∞ (fun y : ℝ => (k, y)) by fun_prop)
    have hder := (expFactor_radial k s r).ofReal_comp.mul
      (((hck.differentiable (by simp)) r).hasDerivAt.const_mul ((s : ℂ) ^ n))
    refine hder.deriv.trans ?_
    simp only [b, Complex.ofReal_mul, Complex.ofReal_pow, pow_add]
    ring
  | add hf hg ihf ihg =>
    refine damped_eq (.add ihf ihg) ?_
    intro k s r
    exact ((((damped_slice hf k s).differentiable (by simp)) r).hasDerivAt.add
      (((damped_slice hg k s).differentiable (by simp)) r).hasDerivAt).deriv

private lemma damped_F {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {f : ℝ → ℝ → ℝ → ℂ} (hf : Damped ψ f) :
    Damped ψ (fun k s r => radFk k (f k s) r) := by
  have h₁ := damped_mul hψ (damped_deriv hf)
    (fun k r => ((2 * radBaseB' k r : ℝ) : ℂ)) (by
      intro p _
      apply ContDiff.contDiffAt
      unfold Function.uncurry radBaseB'
      fun_prop)
  have h₂ := damped_mul hψ hf
    (fun k r => ((radBaseB'' k + radBaseB' k r / r : ℝ) : ℂ)) (by
      intro p hp
      apply smooth_ofReal.contDiffAt.comp
      unfold radBaseB'' radBaseB'
      fun_prop (disch := assumption))
  exact .add h₁ h₂

private lemma damped_D {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {f : ℝ → ℝ → ℝ → ℂ} (hf : Damped ψ f) :
    Damped ψ (fun k s r => radDk k (f k s) r) := by
  have h₁ := damped_mul hψ (damped_deriv hf)
    (fun _ r => ((r⁻¹ : ℝ) : ℂ)) (by
      intro p hp
      apply smooth_ofReal.contDiffAt.comp
      fun_prop (disch := assumption))
  have h₂ := damped_mul hψ hf
    (fun k r => -((r⁻¹ ^ 2 + k ^ 2 : ℝ) : ℂ)) (by
      intro p hp
      apply ContDiffAt.neg
      apply smooth_ofReal.contDiffAt.comp
      fun_prop (disch := assumption))
  refine damped_eq (.add (.add (damped_deriv (damped_deriv hf)) h₁) h₂) ?_
  intro k s r
  unfold radDk
  ring

private lemma damped_drive {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {f : ℝ → ℝ → ℝ → ℂ} (hf : Damped ψ f) :
    Damped ψ (fun k s r => -Complex.I * (s : ℂ) * radFk k (f k s) r) := by
  refine damped_eq (damped_scale hψ (damped_F hψ hf) 1
    (fun _ _ => -Complex.I) (fun _ _ => contDiffAt_const)) ?_
  intro k s r
  ring

private def dampedPrimitive (f : ℝ → ℝ → ℝ → ℂ) (k s r : ℝ) : ℂ :=
  (expFactor k s r : ℂ) *
    ∫ t in (0 : ℝ)..s,
      (Real.exp (t ^ 3 * radBaseB' k r ^ 2 / 3) : ℂ) * f k t r

private lemma damped_primitive {ψ : ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ}
    (hf : Damped ψ f) : Damped ψ (dampedPrimitive f) := by
  induction hf with
  | mono n c hc hz =>
    refine damped_eq (.mono (n + 1)
      (fun k r => c k r / ((n : ℂ) + 1)) ?_ ?_) ?_
    · exact hc.div_const _
    · intro k r hr
      simp [hz k r hr]
    · intro k s r
      have he : (fun t : ℝ =>
          (Real.exp (t ^ 3 * radBaseB' k r ^ 2 / 3) : ℂ) *
            ((expFactor k t r : ℂ) * ((t : ℂ) ^ n * c k r))) =
          fun t => ((t ^ n : ℝ) : ℂ) * c k r := by
        funext t
        unfold expFactor
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul,
          Complex.ofReal_pow]
      unfold dampedPrimitive
      rw [he, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
        integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one]
      ring
  | @add f g hf hg ihf ihg =>
    refine damped_eq (.add ihf ihg) ?_
    intro k s r
    have hi (u : ℝ → ℝ → ℝ → ℂ) (hu : Damped ψ u) :
        IntervalIntegrable (fun t =>
          (Real.exp (t ^ 3 * radBaseB' k r ^ 2 / 3) : ℂ) * u k t r) volume 0 s :=
      (Continuous.mul (by fun_prop) (damped_time hu k r)).intervalIntegrable _ _
    unfold dampedPrimitive
    simp only [mul_add]
    rw [intervalIntegral.integral_add (hi f hf) (hi g hg), mul_add]

private lemma coeffA_damped {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) (j : ℕ) :
    Damped ψ (fun k => coeffA k ψ j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      refine damped_eq (.mono 0 (fun _ r => ψ r)
        (hψ.1.comp contDiff_snd) (fun _ _ hr => core_zero_off hr)) ?_
      intro k s r
      simp [coeffA, expFactor]
    | succ j =>
      cases j with
      | zero =>
        refine damped_eq (damped_primitive (damped_drive hψ (ih 0 (by omega)))) ?_
        intro k s r
        rw [coeffA]
        rfl
      | succ j =>
        refine damped_eq (damped_primitive (.add
          (damped_drive hψ (ih (j + 1) (by omega)))
          (damped_D hψ (ih j (by omega))))) ?_
        intro k s r
        rw [coeffA]
        rfl

private lemma damped_repr {ψ : ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ}
    (hf : Damped ψ f) :
    ∀ᶠ M : ℕ in atTop, ∃ c : Fin M → ℝ → ℝ → ℂ,
      (∀ m, ContDiff ℝ ∞ (Function.uncurry (c m))) ∧
      (∀ m k, tsupport (c m k) ⊆ tsupport ψ) ∧
      ∀ k s r, f k s r = (expFactor k s r : ℂ) *
        ∑ m : Fin M, (s : ℂ) ^ m.val * c m k r := by
  induction hf with
  | mono n c hc hz =>
    filter_upwards [eventually_gt_atTop n] with M hM
    let i : Fin M := ⟨n, hM⟩
    refine ⟨fun m => if m = i then c else fun _ _ => 0, ?_, ?_, ?_⟩
    · intro m
      by_cases hm : m = i
      · simpa only [hm, ↓reduceIte] using hc
      · simp only [hm, ↓reduceIte]
        exact contDiff_const
    · intro m k
      apply supp_of_zero_off
      intro r hr
      by_cases hm : m = i <;> simp [hm, hz k r hr]
    · intro k s r
      rw [Finset.sum_eq_single i]
      · simp [i]
      · intro m _ hm
        simp [hm]
      · simp
  | add hf hg ihf ihg =>
    filter_upwards [ihf, ihg] with M hM hM'
    obtain ⟨c, hc, hcs, hce⟩ := hM
    obtain ⟨d, hd, hds, hde⟩ := hM'
    refine ⟨fun m k r => c m k r + d m k r,
      fun m => (hc m).add (hd m), ?_, ?_⟩
    · intro m k
      apply supp_of_zero_off
      intro r hr
      have h₁ : c m k r = 0 := core_zero_off (fun h => hr (hcs m k h))
      have h₂ : d m k r = 0 := core_zero_off (fun h => hr (hds m k h))
      simp [h₁, h₂]
    · intro k s r
      rw [hce, hde]
      simp only [mul_add, Finset.sum_add_distrib]

private lemma coeffA_polynomial {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) (j : ℕ) :
    ∃ (M : ℕ) (c : Fin M → ℝ → ℝ → ℂ),
      (∀ m, ContDiff ℝ ∞ (Function.uncurry (c m))) ∧
      (∀ m k, tsupport (c m k) ⊆ tsupport ψ) ∧
      ∀ k s r, coeffA k ψ j s r =
        (expFactor k s r : ℂ) *
          ∑ m : Fin M, (s : ℂ) ^ m.val * c m k r := by
  exact (damped_repr (coeffA_damped hψ j)).exists

private lemma coeffA_smooth {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => coeffA p.1 ψ j p.2.1 p.2.2) := by
  obtain ⟨M, c, hc, _, he⟩ := coeffA_polynomial hψ j
  simp_rw [he]
  apply ContDiff.mul
  · unfold expFactor radBaseB'
    fun_prop
  · apply ContDiff.sum
    intro m _
    apply ContDiff.mul
    · fun_prop
    · exact (hc m).comp
        (show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.2)) by fun_prop)

private lemma coeffA_core {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k : ℝ) (j : ℕ) (s : ℝ) :
    IsRadialCore (coeffA k ψ j s) := by
  refine core_of_supp hψ ?_ (coeffA_support k ψ j s)
  exact (coeffA_smooth hψ j).comp
    (show ContDiff ℝ ∞ (fun r : ℝ => (k, s, r)) by fun_prop)

private lemma approxP_smooth {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k h : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (approxP k h ψ N)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
    Complex.exp (-Complex.I * ((radBaseB k p.2 * p.1 : ℝ) : ℂ)) *
      ∑ j ∈ Finset.range (N + 1), (h : ℂ) ^ j * coeffA k ψ j (h * p.1) p.2)
  apply ContDiff.mul
  · unfold radBaseB radBaseV
    fun_prop
  · apply ContDiff.sum
    intro j _
    apply ContDiff.mul contDiff_const
    exact (coeffA_smooth hψ j).comp
      (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => (k, h * p.1, p.2)) by fun_prop)

private lemma approxP_core {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k h : ℝ) (N : ℕ) (τ : ℝ) :
    IsRadialCore (approxP k h ψ N τ) := by
  refine core_of_supp hψ ?_ (approxP_support k h ψ N τ)
  exact (approxP_smooth hψ k h N).comp
    (show ContDiff ℝ ∞ (fun r : ℝ => (τ, r)) by fun_prop)

private lemma baseB_hasDerivAt (k r : ℝ) :
    HasDerivAt (radBaseB k) (radBaseB' k r) r := by
  unfold radBaseB radBaseV radBaseB'
  convert (((hasDerivAt_const r (1 : ℝ)).sub
    ((hasDerivAt_id' r).pow 2)).const_mul k) using 1
  ring

private lemma baseB'_hasDerivAt (k r : ℝ) :
    HasDerivAt (radBaseB' k) (radBaseB'' k) r := by
  unfold radBaseB' radBaseB''
  simpa using (hasDerivAt_id' r).const_mul (-2 * k)

private lemma expFactor_hasDerivAt (k s r : ℝ) :
    HasDerivAt (fun t => expFactor k t r)
      (-(s ^ 2 * radBaseB' k r ^ 2) * expFactor k s r) s := by
  unfold expFactor
  convert (((((hasDerivAt_id' s).pow 3).mul_const
    (radBaseB' k r ^ 2)).div_const 3).neg.exp) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

private def prevD (k : ℝ) (ψ : ℝ → ℂ) (n : ℕ) (s r : ℝ) : ℂ :=
  match n with
  | 0 => 0
  | j + 1 => radDk k (coeffA k ψ j s) r

private def coeffForce (k : ℝ) (ψ : ℝ → ℂ) (n : ℕ) (s r : ℝ) : ℂ :=
  match n with
  | 0 => 0
  | j + 1 =>
    -Complex.I * (s : ℂ) * radFk k (coeffA k ψ j s) r + prevD k ψ j s r

private lemma coeffA_succ_integral (k : ℝ) (ψ : ℝ → ℂ) (n : ℕ) (s r : ℝ) :
    coeffA k ψ (n + 1) s r =
      (expFactor k s r : ℂ) *
        ∫ t in (0 : ℝ)..s,
          (Real.exp (t ^ 3 * radBaseB' k r ^ 2 / 3) : ℂ) *
            coeffForce k ψ (n + 1) t r := by
  cases n with
  | zero => simp [coeffA, expFactor, coeffForce, prevD]
  | succ n => rfl

private lemma prevD_damped {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) (n : ℕ) :
    Damped ψ (fun k s r => prevD k ψ n s r) := by
  cases n with
  | zero => exact damped_zero ψ
  | succ n => exact damped_D hψ (coeffA_damped hψ n)

private lemma coeffForce_continuous {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k : ℝ) (n : ℕ) (r : ℝ) :
    Continuous (fun s => coeffForce k ψ n s r) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    exact damped_time (.add (damped_drive hψ (coeffA_damped hψ n))
      (prevD_damped hψ n)) k r

private lemma coeffA_hasDerivAt {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k : ℝ) (n : ℕ) (s r : ℝ) :
    HasDerivAt (fun t => coeffA k ψ n t r)
      (coeffForce k ψ n s r -
        ((s ^ 2 * radBaseB' k r ^ 2 : ℝ) : ℂ) * coeffA k ψ n s r) s := by
  have he := (expFactor_hasDerivAt k s r).ofReal_comp
  cases n with
  | zero =>
    change HasDerivAt (fun t => (expFactor k t r : ℂ) * ψ r)
      (0 - ((s ^ 2 * radBaseB' k r ^ 2 : ℝ) : ℂ) *
        ((expFactor k s r : ℂ) * ψ r)) s
    convert he.mul_const (ψ r) using 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, zero_sub]
    ring
  | succ n =>
    let g : ℝ → ℂ := fun t =>
      (Real.exp (t ^ 3 * radBaseB' k r ^ 2 / 3) : ℂ) *
        coeffForce k ψ (n + 1) t r
    have hg : Continuous g := by
      exact Continuous.mul (by fun_prop) (coeffForce_continuous hψ k (n + 1) r)
    have hi : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, g t) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hc : (expFactor k s r : ℂ) *
        (Real.exp (s ^ 3 * radBaseB' k r ^ 2 / 3) : ℂ) = 1 := by
      unfold expFactor
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one]
    simp_rw [coeffA_succ_integral k ψ n]
    change HasDerivAt (fun t => (expFactor k t r : ℂ) *
      ∫ u in (0 : ℝ)..t, g u)
      (coeffForce k ψ (n + 1) s r -
        ((s ^ 2 * radBaseB' k r ^ 2 : ℝ) : ℂ) *
          ((expFactor k s r : ℂ) * ∫ u in (0 : ℝ)..s, g u)) s
    have hcg : (expFactor k s r : ℂ) * g s = coeffForce k ψ (n + 1) s r := by
      dsimp [g]
      rw [← mul_assoc, hc, one_mul]
    convert he.mul hi using 1
    rw [hcg]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring

private lemma coeffA_ode {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k : ℝ) (n : ℕ) (s r : ℝ) :
    deriv (fun t => coeffA k ψ n t r) s +
      ((s ^ 2 * radBaseB' k r ^ 2 : ℝ) : ℂ) * coeffA k ψ n s r =
        coeffForce k ψ n s r := by
  rw [(coeffA_hasDerivAt hψ k n s r).deriv]
  ring

private def wave (k t r : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((radBaseB k r * t : ℝ) : ℂ))

private lemma wave_norm (k t r : ℝ) : ‖wave k t r‖ = 1 := by
  unfold wave
  rw [Complex.norm_exp]
  simp

private lemma wave_hasDerivAt (k t r : ℝ) :
    HasDerivAt (wave k t)
      (wave k t r * (-Complex.I * (t : ℂ) * (radBaseB' k r : ℂ))) r := by
  unfold wave
  convert (((baseB_hasDerivAt k r).mul_const t).ofReal_comp.const_mul
    (-Complex.I)).cexp using 1
  push_cast
  ring

private lemma wave_time_hasDerivAt (k t r : ℝ) :
    HasDerivAt (fun u => wave k u r)
      (wave k t r * (-Complex.I * (radBaseB k r : ℂ))) t := by
  unfold wave
  convert (((hasDerivAt_id' t).const_mul (radBaseB k r)).ofReal_comp.const_mul
    (-Complex.I)).cexp using 1
  push_cast
  ring

private lemma wave_mul_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (k t r : ℝ) :
    deriv (fun y => wave k t y * f y) r =
      wave k t r * (deriv f r -
        Complex.I * (t : ℂ) * (radBaseB' k r : ℂ) * f r) := by
  refine ((wave_hasDerivAt k t r).mul
    ((hf.differentiable (by simp)) r).hasDerivAt).deriv.trans ?_
  ring

private lemma wave_radDk {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (k t r : ℝ) :
    radDk k (fun y => wave k t y * f y) r =
      wave k t r * (radDk k f r -
        Complex.I * (t : ℂ) * radFk k f r -
        (t : ℂ) ^ 2 * ((radBaseB' k r ^ 2 : ℝ) : ℂ) * f r) := by
  let q : ℝ → ℂ := fun y =>
    deriv f y - Complex.I * (t : ℂ) * (radBaseB' k y : ℂ) * f y
  have hd : deriv (fun y => wave k t y * f y) = fun y => wave k t y * q y :=
    funext (wave_mul_deriv hf k t)
  have hf' : ContDiff ℝ ∞ (deriv f) := smooth_deriv hf
  have hq : ContDiff ℝ ∞ q := by
    unfold q radBaseB'
    fun_prop
  have hqd : deriv q r =
      deriv (deriv f) r -
        (Complex.I * (t : ℂ) * (radBaseB'' k : ℂ) * f r +
          Complex.I * (t : ℂ) * (radBaseB' k r : ℂ) * deriv f r) := by
    have hd₁ := ((hf'.differentiable (by simp)) r).hasDerivAt
    have hd₂ := (((baseB'_hasDerivAt k r).ofReal_comp.const_mul
      (Complex.I * (t : ℂ))).mul ((hf.differentiable (by simp)) r).hasDerivAt)
    exact (hd₁.sub hd₂).deriv
  unfold radDk
  rw [hd, wave_mul_deriv hq k t r, hqd]
  dsimp [q]
  unfold radFk
  push_cast
  simp only [div_eq_mul_inv]
  linear_combination
    (wave k t r * (t : ℂ) ^ 2 * (radBaseB' k r : ℂ) ^ 2 * f r) *
      Complex.I_sq

private lemma radDk_const_mul {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (k : ℝ) (c : ℂ) (r : ℝ) :
    radDk k (fun y => c * f y) r = c * radDk k f r := by
  have hd : deriv (fun y => c * f y) = fun y => c * deriv f y := by
    funext y
    exact (((hf.differentiable (by simp)) y).hasDerivAt.const_mul c).deriv
  have hf' : ContDiff ℝ ∞ (deriv f) := smooth_deriv hf
  unfold radDk
  rw [hd, (((hf'.differentiable (by simp)) r).hasDerivAt.const_mul c).deriv]
  ring

private lemma radDk_add {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k r : ℝ) :
    radDk k (fun y => f y + g y) r = radDk k f r + radDk k g r := by
  have hd : deriv (fun y => f y + g y) = fun y => deriv f y + deriv g y := by
    funext y
    exact (((hf.differentiable (by simp)) y).hasDerivAt.add
      ((hg.differentiable (by simp)) y).hasDerivAt).deriv
  have hf' : ContDiff ℝ ∞ (deriv f) := smooth_deriv hf
  have hg' : ContDiff ℝ ∞ (deriv g) := smooth_deriv hg
  have hdd : deriv (fun y => deriv f y + deriv g y) r =
      deriv (deriv f) r + deriv (deriv g) r :=
    (((hf'.differentiable (by simp)) r).hasDerivAt.add
      ((hg'.differentiable (by simp)) r).hasDerivAt).deriv
  unfold radDk
  rw [hd, hdd]
  ring

private lemma radDk_sub {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k r : ℝ) :
    radDk k (fun y => f y - g y) r = radDk k f r - radDk k g r := by
  have hd : deriv (fun y => f y - g y) = fun y => deriv f y - deriv g y := by
    funext y
    exact (((hf.differentiable (by simp)) y).hasDerivAt.sub
      ((hg.differentiable (by simp)) y).hasDerivAt).deriv
  have hf' : ContDiff ℝ ∞ (deriv f) := smooth_deriv hf
  have hg' : ContDiff ℝ ∞ (deriv g) := smooth_deriv hg
  have hdd : deriv (fun y => deriv f y - deriv g y) r =
      deriv (deriv f) r - deriv (deriv g) r :=
    (((hf'.differentiable (by simp)) r).hasDerivAt.sub
      ((hg'.differentiable (by simp)) r).hasDerivAt).deriv
  unfold radDk
  rw [hd, hdd]
  ring

private def residual (ν k : ℝ) (P : ℝ → ℝ → ℂ) (t r : ℝ) : ℂ :=
  deriv (fun u => P u r) t - (ν : ℂ) * radDk k (P t) r +
    Complex.I * (radBaseB k r : ℂ) * P t r

private def residualAmp (k h : ℝ) (ψ : ℝ → ℂ) (N : ℕ) (s r : ℝ) : ℂ :=
  Complex.I * (s : ℂ) * radFk k (coeffA k ψ N s) r -
    prevD k ψ N s r - (h : ℂ) * radDk k (coeffA k ψ N s) r

private def approxTerm (k h : ℝ) (ψ : ℝ → ℂ) (n : ℕ) (t r : ℝ) : ℂ :=
  (h : ℂ) ^ n * (wave k t r * coeffA k ψ n (h * t) r)

private lemma approxP_succ (k h : ℝ) (ψ : ℝ → ℂ) (n : ℕ) :
    approxP k h ψ (n + 1) = fun t r =>
      approxP k h ψ n t r + approxTerm k h ψ (n + 1) t r := by
  funext t r
  unfold approxP approxTerm wave
  rw [Finset.sum_range_succ]
  ring

private lemma approxP_zero (k h : ℝ) (ψ : ℝ → ℂ) :
    approxP k h ψ 0 = approxTerm k h ψ 0 := by
  funext t r
  simp [approxP, approxTerm, wave]

private lemma approxTerm_smooth {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k h : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (approxTerm k h ψ n)) := by
  have hc := (coeffA_smooth hψ n).comp
    (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => (k, h * p.1, p.2)) by fun_prop)
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
    (h : ℂ) ^ n * (wave k p.1 p.2 * coeffA k ψ n (h * p.1) p.2))
  apply ContDiff.mul contDiff_const
  apply ContDiff.mul _ hc
  unfold wave radBaseB radBaseV
  fun_prop

private lemma residual_add {P Q : ℝ → ℝ → ℂ}
    (hP : ContDiff ℝ ∞ (Function.uncurry P))
    (hQ : ContDiff ℝ ∞ (Function.uncurry Q)) (ν k t r : ℝ) :
    residual ν k (fun u y => P u y + Q u y) t r =
      residual ν k P t r + residual ν k Q t r := by
  have hp : ContDiff ℝ ∞ (P t) :=
    hP.comp (show ContDiff ℝ ∞ (fun y : ℝ => (t, y)) by fun_prop)
  have hq : ContDiff ℝ ∞ (Q t) :=
    hQ.comp (show ContDiff ℝ ∞ (fun y : ℝ => (t, y)) by fun_prop)
  have hp' : ContDiff ℝ ∞ (fun u => P u r) :=
    hP.comp (show ContDiff ℝ ∞ (fun u : ℝ => (u, r)) by fun_prop)
  have hq' : ContDiff ℝ ∞ (fun u => Q u r) :=
    hQ.comp (show ContDiff ℝ ∞ (fun u : ℝ => (u, r)) by fun_prop)
  have hdt : deriv (fun u => P u r + Q u r) t =
      deriv (fun u => P u r) t + deriv (fun u => Q u r) t :=
    (((hp'.differentiable (by simp)) t).hasDerivAt.add
      ((hq'.differentiable (by simp)) t).hasDerivAt).deriv
  unfold residual
  rw [radDk_add hp hq, hdt]
  ring

private lemma residual_term {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k h : ℝ) (n : ℕ) (t r : ℝ) :
    residual (h ^ 3) k (approxTerm k h ψ n) t r =
      wave k t r * (h : ℂ) ^ n *
        ((h : ℂ) * coeffForce k ψ n (h * t) r +
          (h : ℂ) ^ 2 *
            (Complex.I * ((h * t : ℝ) : ℂ) * radFk k (coeffA k ψ n (h * t)) r -
              (h : ℂ) * radDk k (coeffA k ψ n (h * t)) r)) := by
  have hc := (coeffA_core hψ k n (h * t)).1
  have hw : ContDiff ℝ ∞ (wave k t) := by
    unfold wave radBaseB radBaseV
    fun_prop
  have hd := (coeffA_hasDerivAt hψ k n (h * t) r).scomp t
    ((hasDerivAt_id' t).const_mul h)
  have htt := ((wave_time_hasDerivAt k t r).mul hd).const_mul ((h : ℂ) ^ n)
  unfold residual approxTerm
  rw [radDk_const_mul (hw.mul hc), wave_radDk hc]
  have htd : deriv (fun u => (h : ℂ) ^ n *
      (wave k u r * coeffA k ψ n (h * u) r)) t =
      (h : ℂ) ^ n *
        (wave k t r * (-Complex.I * (radBaseB k r : ℂ)) *
            coeffA k ψ n (h * t) r +
          wave k t r * ((h : ℂ) *
            (coeffForce k ψ n (h * t) r -
              (((h * t) ^ 2 * radBaseB' k r ^ 2 : ℝ) : ℂ) *
                coeffA k ψ n (h * t) r))) := by
    simpa only [Function.comp_def, Pi.mul_apply, mul_one, Complex.real_smul] using htt.deriv
  rw [htd]
  push_cast
  ring

private lemma residual_approxP {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (k h : ℝ) (N : ℕ) (t r : ℝ) :
    residual (h ^ 3) k (approxP k h ψ N) t r =
      wave k t r * (h : ℂ) ^ (N + 2) * residualAmp k h ψ N (h * t) r := by
  induction N with
  | zero =>
    rw [approxP_zero, residual_term hψ]
    simp only [residualAmp, coeffForce, prevD, pow_zero]
    ring
  | succ n ih =>
    rw [approxP_succ, residual_add (approxP_smooth hψ k h n)
      (approxTerm_smooth hψ k h (n + 1)), ih, residual_term hψ]
    simp only [residualAmp, coeffForce, prevD, pow_succ]
    ring

private def phaseDensity (k p q : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℝ :=
  (‖(p : ℂ) * deriv f r - Complex.I * (q : ℂ) * (radBaseB' k r : ℂ) * f r‖ ^ 2 +
    (r⁻¹ ^ 2 + k ^ 2) * ‖(p : ℂ) * f r‖ ^ 2) * r

private lemma phaseDensity_continuous {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {f : X → ℝ → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hz : ∀ x r, r ∉ tsupport ψ → f x r = 0)
    {k p q : X → ℝ} (hk : Continuous k) (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun y : X × ℝ => phaseDensity (k y.1) (p y.1) (q y.1) (f y.1) y.2) := by
  let U := Function.uncurry f
  let V : X × ℝ → ℂ := fun y => deriv (f y.1) y.2
  have hU : Continuous U := hf.continuous
  have hV : Continuous V := (smooth_radial hf).continuous
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x.2 = 0
  · have h0 : x.2 ∉ tsupport ψ := by
      rw [hx]
      exact fun hm => lt_irrefl _ (hψ.2.2 hm).1
    have he : (fun y : X × ℝ =>
        phaseDensity (k y.1) (p y.1) (q y.1) (f y.1) y.2) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [(continuous_snd.continuousAt (x := x))
        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds h0)] with y hy
      simp [phaseDensity, hz y.1 y.2 hy, deriv_zero_off (hz y.1) hy]
    rw [ContinuousAt, he.eq_of_nhds]
    exact tendsto_const_nhds.congr' he.symm
  · change ContinuousAt (fun y : X × ℝ =>
      (‖(p y.1 : ℂ) * V y - Complex.I * (q y.1 : ℂ) *
        (radBaseB' (k y.1) y.2 : ℂ) * U y‖ ^ 2 +
        (y.2⁻¹ ^ 2 + k y.1 ^ 2) * ‖(p y.1 : ℂ) * U y‖ ^ 2) * y.2) x
    unfold radBaseB'
    fun_prop (disch := assumption)

private lemma compact_density_bound {X : Type} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) {G : X → ℝ → ℝ}
    (hG : Continuous (Function.uncurry G)) :
    ∃ C > 0, ∀ x ∈ S,
      IntegrableOn (G x) (Set.Ioo (0 : ℝ) 1) ∧
      (∫ r in Set.Ioo (0 : ℝ) 1, G x r) ≤ C ^ 2 := by
  obtain ⟨M, hM⟩ := (hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hG.continuousOn
  let C := max M 1
  have hC : 1 ≤ C := le_max_right _ _
  refine ⟨C, by linarith, ?_⟩
  intro x hx
  have hc : Continuous (G x) :=
    hG.comp (show Continuous (fun r : ℝ => (x, r)) by fun_prop)
  have hi : IntegrableOn (G x) (Set.Ioo (0 : ℝ) 1) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hiC : IntegrableOn (fun _ : ℝ => C) (Set.Ioo (0 : ℝ) 1) :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, C := by
      apply integral_mono_ae hi hiC
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hm : ‖G x r‖ ≤ M := hM (x, r) ⟨hx, hr.1.le, hr.2.le⟩
      rw [Real.norm_eq_abs] at hm
      exact (le_abs_self _).trans (hm.trans (le_max_left _ _))
    _ = C := by
      rw [setIntegral_const]
      simp [Measure.real, Real.volume_Ioo]
    _ ≤ C ^ 2 := by nlinarith

private lemma wave_density {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (k t c p r : ℝ) :
    let u := fun y => (c : ℂ) * (wave k t y * f y)
    p ^ 2 * ((‖deriv u r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖u r‖ ^ 2) * r) =
      c ^ 2 * phaseDensity k p (p * t) f r := by
  have hd : deriv (fun y => (c : ℂ) * (wave k t y * f y)) r =
      (c : ℂ) * deriv (fun y => wave k t y * f y) r := by
    have hw : DifferentiableAt ℝ (fun y => wave k t y * f y) r :=
      (wave_hasDerivAt k t r).differentiableAt.mul
        ((hf.differentiable (by simp)) r)
    exact (hw.hasDerivAt.const_mul (c : ℂ)).deriv
  have he : (p : ℂ) * deriv f r -
      Complex.I * ((p * t : ℝ) : ℂ) * (radBaseB' k r : ℂ) * f r =
      (p : ℂ) * (deriv f r -
        Complex.I * (t : ℂ) * (radBaseB' k r : ℂ) * f r) := by
    rw [Complex.ofReal_mul]
    ring
  dsimp only
  rw [hd, wave_mul_deriv hf, phaseDensity, he]
  simp only [norm_mul, wave_norm, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma residualAmp_smooth {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) (N : ℕ) :
    ContDiff ℝ ∞ (fun y : (ℝ × ℝ × ℝ) × ℝ =>
      residualAmp y.1.1 y.1.2.1 ψ N y.1.2.2 y.2) := by
  have hmap : ContDiff ℝ ∞ (fun y : (ℝ × ℝ × ℝ) × ℝ =>
      (y.1.1, y.1.2.2, y.2)) := by fun_prop
  have hF := (damped_smooth (damped_F hψ (coeffA_damped hψ N))).comp hmap
  have hD := (damped_smooth (damped_D hψ (coeffA_damped hψ N))).comp hmap
  have hp := (damped_smooth (prevD_damped hψ N)).comp hmap
  unfold residualAmp
  exact ((ContDiff.mul (by fun_prop) hF).sub hp).sub
    (ContDiff.mul (by fun_prop) hD)

private lemma residualAmp_zero_off {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) (N : ℕ)
    (k h s r : ℝ) (hr : r ∉ tsupport ψ) :
    residualAmp k h ψ N s r = 0 := by
  have hF : radFk k (coeffA k ψ N s) r = 0 :=
    damped_zero_off (damped_F hψ (coeffA_damped hψ N)) k s r hr
  have hD : radDk k (coeffA k ψ N s) r = 0 :=
    damped_zero_off (damped_D hψ (coeffA_damped hψ N)) k s r hr
  have hp : prevD k ψ N s r = 0 :=
    damped_zero_off (prevD_damped hψ N) k s r hr
  simp [residualAmp, hF, hD, hp]

private lemma residual_bounds {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (N : ℕ) {K : Set ℝ} (hK : IsCompact K) {a₁ : ℝ} (_ha₁ : 0 < a₁) :
    ∃ C > 0, ∀ k ∈ K, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      ∀ t ≥ 0, h * t ≤ a₁ →
        let E := residual (h ^ 3) k (approxP k h ψ N) t
        radL2 E ≤ C * h ^ (N + 2) ∧
        radVk k E ≤ C * h ^ (N + 1) ∧
        IntegrableOn (fun r => ‖E r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) ∧
        IntegrableOn (fun r =>
          (‖deriv E r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖E r‖ ^ 2) * r)
          (Set.Ioo (0 : ℝ) 1) := by
  let S := K ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) a₁)
  have hS : IsCompact S := hK.prod (isCompact_Icc.prod isCompact_Icc)
  let f : (ℝ × ℝ × ℝ) → ℝ → ℂ :=
    fun x => residualAmp x.1 x.2.1 ψ N x.2.2
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := residualAmp_smooth hψ N
  have hz : ∀ x r, r ∉ tsupport ψ → f x r = 0 :=
    fun x => residualAmp_zero_off hψ N x.1 x.2.1 x.2.2
  let A : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun x r => ‖f x r‖ ^ 2 * r
  let B : (ℝ × ℝ × ℝ) → ℝ → ℝ :=
    fun x => phaseDensity x.1 x.2.1 x.2.2 (f x)
  have hA : Continuous (Function.uncurry A) :=
    (hf.continuous.norm.pow 2).mul continuous_snd
  have hB : Continuous (Function.uncurry B) :=
    phaseDensity_continuous hψ hf hz
      (k := fun x => x.1) (p := fun x => x.2.1) (q := fun x => x.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨C₁, hC₁, h₁⟩ := compact_density_bound hS hA
  obtain ⟨C₂, hC₂, h₂⟩ := compact_density_bound hS hB
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro k hk h hh t ht htime
  have hh0 := hh.1
  let x := (k, h, h * t)
  have hx : x ∈ S := ⟨hk, ⟨hh0.le, hh.2⟩, mul_nonneg hh0.le ht, htime⟩
  obtain ⟨hiA, hbA⟩ := h₁ x hx
  obtain ⟨hiB, hbB⟩ := h₂ x hx
  let E := residual (h ^ 3) k (approxP k h ψ N) t
  have hs : ContDiff ℝ ∞ (f x) :=
    hf.comp (show ContDiff ℝ ∞ (fun r : ℝ => (x, r)) by fun_prop)
  have he : E = fun r => ((h ^ (N + 2) : ℝ) : ℂ) *
      (wave k t r * f x r) := by
    funext r
    unfold E
    rw [residual_approxP hψ, Complex.ofReal_pow]
    change wave k t r * (h : ℂ) ^ (N + 2) * f x r = _
    ring
  have hl : (fun r => ‖E r‖ ^ 2 * r) =
      fun r => (h ^ (N + 2)) ^ 2 * A x r := by
    funext r
    rw [he]
    simp only [A, norm_mul, wave_norm, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hv : (fun r => (‖deriv E r‖ ^ 2 +
      (r⁻¹ ^ 2 + k ^ 2) * ‖E r‖ ^ 2) * r) =
      fun r => (h ^ (N + 1)) ^ 2 * B x r := by
    funext r
    apply mul_left_cancel₀ (show h ^ 2 ≠ 0 by positivity)
    rw [he]
    have hw := wave_density hs k t (h ^ (N + 2)) h r
    dsimp only at hw
    rw [hw]
    change (h ^ (N + 2)) ^ 2 * B x r = _
    rw [pow_succ h (N + 1)]
    ring
  change radL2 E ≤ _ ∧ radVk k E ≤ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold radL2 radL2Sq
    rw [hl, integral_const_mul]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (h ^ (N + 2)) ^ 2 * C₁ ^ 2 :=
        mul_le_mul_of_nonneg_left hbA (sq_nonneg _)
      _ = (C₁ * h ^ (N + 2)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _
  · unfold radVk radVkSq
    rw [hv, integral_const_mul]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (h ^ (N + 1)) ^ 2 * C₂ ^ 2 :=
        mul_le_mul_of_nonneg_left hbB (sq_nonneg _)
      _ = (C₂ * h ^ (N + 1)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _
  · change IntegrableOn (fun r => ‖E r‖ ^ 2 * r) _
    rw [hl]
    exact hiA.const_mul _
  · change IntegrableOn (fun r => (‖deriv E r‖ ^ 2 +
      (r⁻¹ ^ 2 + k ^ 2) * ‖E r‖ ^ 2) * r) _
    rw [hv]
    exact hiB.const_mul _

private lemma l2sq_nonneg (f : ℝ → ℂ) : 0 ≤ radL2Sq f := by
  unfold radL2Sq
  exact setIntegral_nonneg measurableSet_Ioo
    (fun r hr => mul_nonneg (sq_nonneg _) hr.1.le)

private lemma vksq_nonneg (k : ℝ) (f : ℝ → ℂ) : 0 ≤ radVkSq k f := by
  unfold radVkSq
  apply setIntegral_nonneg measurableSet_Ioo
  intro r hr
  have hr0 := hr.1.le
  positivity

private lemma l2_sq (f : ℝ → ℂ) : radL2 f ^ 2 = radL2Sq f :=
  Real.sq_sqrt (l2sq_nonneg f)

private lemma vk_sq (k : ℝ) (f : ℝ → ℂ) : radVk k f ^ 2 = radVkSq k f :=
  Real.sq_sqrt (vksq_nonneg k f)

private lemma l2_nonneg (f : ℝ → ℂ) : 0 ≤ radL2 f :=
  Real.sqrt_nonneg _

private lemma vk_nonneg (k : ℝ) (f : ℝ → ℂ) : 0 ≤ radVk k f :=
  Real.sqrt_nonneg _

private lemma commutator_re {e : ℝ → ℂ} {r : ℝ}
    (he : DifferentiableAt ℝ e r) (k : ℝ) :
    (deriv (fun y => Complex.I * (radBaseB k y : ℂ) * e y) r *
        starRingEnd ℂ (deriv e r) +
      (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) *
        (Complex.I * (radBaseB k r : ℂ) * e r) * starRingEnd ℂ (e r)).re =
      (Complex.I * (radBaseB' k r : ℂ) * e r *
        starRingEnd ℂ (deriv e r)).re := by
  have hd : deriv (fun y => Complex.I * (radBaseB k y : ℂ) * e y) r =
      Complex.I * (radBaseB' k r : ℂ) * e r +
        Complex.I * (radBaseB k r : ℂ) * deriv e r :=
    (((baseB_hasDerivAt k r).ofReal_comp.const_mul Complex.I).mul
      he.hasDerivAt).deriv
  rw [hd]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma integral_young_bound
    {g A B : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : IntegrableOn A (Set.Ioo (0 : ℝ) 1))
    (hB : IntegrableOn B (Set.Ioo (0 : ℝ) 1))
    (ha' : (∫ r in Set.Ioo (0 : ℝ) 1, A r) ≤ a ^ 2)
    (hb' : (∫ r in Set.Ioo (0 : ℝ) 1, B r) ≤ b ^ 2)
    (hg : ∀ t > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      2 * t * g r ≤ A r + t ^ 2 * B r) :
    (∫ r in Set.Ioo (0 : ℝ) 1, g r) ≤ a * b := by
  by_cases hgi : IntegrableOn g (Set.Ioo (0 : ℝ) 1)
  · have hi : ∀ t > 0,
        2 * t * (∫ r in Set.Ioo (0 : ℝ) 1, g r) ≤ a ^ 2 + t ^ 2 * b ^ 2 := by
      intro t ht
      have hm := integral_mono_ae
        (hgi.const_mul (2 * t)) (hA.add (hB.const_mul (t ^ 2)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact hg t ht r hr)
      simp only [Pi.add_apply] at hm
      rw [integral_const_mul, integral_add hA (hB.const_mul (t ^ 2)),
        integral_const_mul] at hm
      exact hm.trans (add_le_add ha' (mul_le_mul_of_nonneg_left hb' (sq_nonneg t)))
    let x := ∫ r in Set.Ioo (0 : ℝ) 1, g r
    change x ≤ a * b
    by_contra! hx
    have hx0 : 0 < x := lt_of_le_of_lt (mul_nonneg ha hb) hx
    by_cases hb0 : b = 0
    · have hw := hi ((a ^ 2 + 1) / (2 * x)) (by positivity)
      change 2 * ((a ^ 2 + 1) / (2 * x)) * x ≤
        a ^ 2 + ((a ^ 2 + 1) / (2 * x)) ^ 2 * b ^ 2 at hw
      rw [hb0] at hw
      field_simp at hw
      nlinarith
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hw := hi (x / b ^ 2) (by positivity)
      change 2 * (x / b ^ 2) * x ≤ a ^ 2 + (x / b ^ 2) ^ 2 * b ^ 2 at hw
      field_simp at hw
      nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < x + a * b by positivity)]
  · rw [integral_undef hgi]
    exact mul_nonneg ha hb

private lemma neg_re_mul_conj_le (x y : ℂ) :
    -(x * starRingEnd ℂ y).re ≤ ‖x‖ * ‖y‖ := by
  calc
    _ ≤ |(x * starRingEnd ℂ y).re| := neg_le_abs _
    _ ≤ ‖x * starRingEnd ℂ y‖ := Complex.abs_re_le_norm _
    _ = _ := by simp

private lemma l2_form_bound {ν k : ℝ} (hν : 0 < ν)
    {e E : ℝ → ℂ}
    (he : IntegrableOn (fun r => ‖e r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1))
    (hE : IntegrableOn (fun r => ‖E r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1)) :
    (∫ r in Set.Ioo (0 : ℝ) 1,
      (-(ν : ℂ) * (((‖deriv e r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖e r‖ ^ 2 : ℝ)) : ℂ) -
        Complex.I * (radBaseB k r : ℂ) * ((‖e r‖ ^ 2 : ℝ) : ℂ) -
        E r * starRingEnd ℂ (e r)).re * r) ≤ radL2 E * radL2 e := by
  apply integral_young_bound (l2_nonneg E) (l2_nonneg e) hE he
    (l2_sq E).ge (l2_sq e).ge
  intro t ht r hr
  have hn := neg_re_mul_conj_le (E r) (e r)
  have hv : 0 ≤ ν * (‖deriv e r‖ ^ 2 +
      (r⁻¹ ^ 2 + k ^ 2) * ‖e r‖ ^ 2) := by positivity
  have hp :
      (-(ν : ℂ) * (((‖deriv e r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖e r‖ ^ 2 : ℝ)) : ℂ) -
        Complex.I * (radBaseB k r : ℂ) * ((‖e r‖ ^ 2 : ℝ) : ℂ) -
        E r * starRingEnd ℂ (e r)).re ≤ ‖E r‖ * ‖e r‖ := by
    simp only [Complex.sub_re, neg_mul, Complex.neg_re,
      Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hn ⊢
    linarith
  have hy : 2 * t * (‖E r‖ * ‖e r‖) ≤ ‖E r‖ ^ 2 + t ^ 2 * ‖e r‖ ^ 2 := by
    nlinarith [sq_nonneg (‖E r‖ - t * ‖e r‖)]
  rw [← mul_assoc, ← mul_assoc (t ^ 2), ← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * t)).trans hy) hr.1.le

private lemma vk_form_bound {ν k M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hB : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |radBaseB' k r| ≤ M)
    {e E : ℝ → ℂ}
    (hes : ContDiffOn ℝ ∞ e (Set.Ioo (0 : ℝ) 1))
    (hel : IntegrableOn (fun r => ‖e r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1))
    (hev : IntegrableOn (fun r =>
      (‖deriv e r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖e r‖ ^ 2) * r)
      (Set.Ioo (0 : ℝ) 1))
    (hEv : IntegrableOn (fun r =>
      (‖deriv E r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖E r‖ ^ 2) * r)
      (Set.Ioo (0 : ℝ) 1)) :
    (∫ r in Set.Ioo (0 : ℝ) 1,
      (-(ν : ℂ) * ((‖radDk k e r‖ ^ 2 : ℝ) : ℂ) -
        (deriv (fun y => Complex.I * (radBaseB k y : ℂ) * e y) r *
            starRingEnd ℂ (deriv e r) +
          (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) *
            (Complex.I * (radBaseB k r : ℂ) * e r) * starRingEnd ℂ (e r)) -
        (deriv E r * starRingEnd ℂ (deriv e r) +
          (((r⁻¹ ^ 2 + k ^ 2 : ℝ)) : ℂ) * E r * starRingEnd ℂ (e r))).re * r) ≤
      (2 * (M * radL2 e + radVk k E)) * radVk k e := by
  let A : ℝ → ℝ := fun r =>
    2 * M ^ 2 * (‖e r‖ ^ 2 * r) +
      2 * ((‖deriv E r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖E r‖ ^ 2) * r)
  have hiA : IntegrableOn A (Set.Ioo (0 : ℝ) 1) :=
    (hel.const_mul (2 * M ^ 2)).add (hEv.const_mul 2)
  have hle := l2_nonneg e
  have hvE := vk_nonneg k E
  have hbA : (∫ r in Set.Ioo (0 : ℝ) 1, A r) ≤
      (2 * (M * radL2 e + radVk k E)) ^ 2 := by
    unfold A
    rw [integral_add (hel.const_mul (2 * M ^ 2)) (hEv.const_mul 2),
      integral_const_mul, integral_const_mul]
    change 2 * M ^ 2 * radL2Sq e + 2 * radVkSq k E ≤ _
    rw [← l2_sq, ← vk_sq]
    nlinarith [sq_nonneg (M * radL2 e), sq_nonneg (radVk k E),
      mul_nonneg (mul_nonneg hM hle) hvE]
  apply integral_young_bound (by positivity) (vk_nonneg k e) hiA hev
    hbA (vk_sq k e).ge
  intro t ht r hr
  have hed : DifferentiableAt ℝ e r :=
    ((hes r hr).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)
  let z := r⁻¹ ^ 2 + k ^ 2
  have hz : 0 ≤ z := by unfold z; positivity
  have h₁ : -(Complex.I * (radBaseB' k r : ℂ) * e r *
      starRingEnd ℂ (deriv e r)).re ≤ M * ‖e r‖ * ‖deriv e r‖ := by
    calc
      _ ≤ ‖Complex.I * (radBaseB' k r : ℂ) * e r‖ * ‖deriv e r‖ :=
        neg_re_mul_conj_le _ _
      _ = |radBaseB' k r| * ‖e r‖ * ‖deriv e r‖ := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hB r hr) (norm_nonneg _)) (norm_nonneg _)
  have h₂ := neg_re_mul_conj_le (deriv E r) (deriv e r)
  have h₃ : -((z : ℂ) * E r * starRingEnd ℂ (e r)).re ≤
      z * ‖E r‖ * ‖e r‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
      using neg_re_mul_conj_le ((z : ℂ) * E r) (e r)
  have h₄ : (-(ν : ℂ) * ((‖radDk k e r‖ ^ 2 : ℝ) : ℂ)).re ≤ 0 := by
    rw [neg_mul, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
    exact neg_nonpos.mpr (by positivity)
  have hp :
      (-(ν : ℂ) * ((‖radDk k e r‖ ^ 2 : ℝ) : ℂ) -
        (deriv (fun y => Complex.I * (radBaseB k y : ℂ) * e y) r *
          starRingEnd ℂ (deriv e r) + (z : ℂ) *
          (Complex.I * (radBaseB k r : ℂ) * e r) * starRingEnd ℂ (e r)) -
        (deriv E r * starRingEnd ℂ (deriv e r) +
          (z : ℂ) * E r * starRingEnd ℂ (e r))).re ≤
        M * ‖e r‖ * ‖deriv e r‖ + ‖deriv E r‖ * ‖deriv e r‖ +
          z * ‖E r‖ * ‖e r‖ := by
    rw [Complex.sub_re, Complex.sub_re, commutator_re hed k, Complex.add_re]
    linarith only [h₁, h₂, h₃, h₄]
  have hy : 2 * t * (M * ‖e r‖ * ‖deriv e r‖ +
      ‖deriv E r‖ * ‖deriv e r‖ + z * ‖E r‖ * ‖e r‖) ≤
      2 * M ^ 2 * ‖e r‖ ^ 2 +
        2 * (‖deriv E r‖ ^ 2 + z * ‖E r‖ ^ 2) +
        t ^ 2 * (‖deriv e r‖ ^ 2 + z * ‖e r‖ ^ 2) := by
    nlinarith only [sq_nonneg (2 * M * ‖e r‖ - t * ‖deriv e r‖),
      sq_nonneg (2 * ‖deriv E r‖ - t * ‖deriv e r‖),
      mul_nonneg hz (sq_nonneg (‖E r‖ - t * ‖e r‖)),
      mul_nonneg hz (sq_nonneg ‖E r‖)]
  have hw := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * t)).trans hy) hr.1.le
  unfold A
  unfold z at hw
  simpa only [mul_assoc, add_mul] using hw

private lemma sqrt_energy_bound {Y : ℝ → ℝ} {T L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hc : ContinuousOn Y (Set.Ici (0 : ℝ)))
    (h0 : Y 0 = 0)
    (hn : ∀ t ≥ 0, 0 ≤ Y t)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ d, HasDerivAt Y d t ∧ d ≤ 2 * L * Real.sqrt (Y t)) :
    Real.sqrt (Y T) ≤ T * L := by
  by_cases ht : T = 0
  · simp [ht, h0]
  have hT' : 0 < T := lt_of_le_of_ne hT (Ne.symm ht)
  apply le_of_forall_pos_le_add
  intro ε hε
  let g : ℝ → ℝ := fun t => Real.sqrt (Y t + ε ^ 2)
  have hgc : ContinuousOn g (Set.Icc 0 T) := by
    exact ((hc.mono Set.Icc_subset_Ici_self).add continuousOn_const).sqrt
  have hgd : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ d, HasDerivAt g d t ∧ d ≤ L := by
    intro t ht'
    obtain ⟨d, hdt, hdle⟩ := hd t ht'
    have hyt := hn t ht'.1.le
    have hp : 0 < Y t + ε ^ 2 := by positivity
    refine ⟨d / (2 * Real.sqrt (Y t + ε ^ 2)),
      (hdt.add_const (ε ^ 2)).sqrt hp.ne', ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (Y t + ε ^ 2))).2
    have hs := Real.sqrt_le_sqrt (show Y t ≤ Y t + ε ^ 2 by nlinarith)
    exact hdle.trans (by
      nlinarith [mul_le_mul_of_nonneg_left hs hL])
  have hgdiff : DifferentiableOn ℝ g (Set.Ioo 0 T) := by
    intro t ht'
    obtain ⟨d, hdt, _⟩ := hgd t ht'
    exact hdt.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht', hte⟩ := exists_deriv_eq_slope g hT' hgc hgdiff
  obtain ⟨d, hdt, hdle⟩ := hgd t ht'
  rw [hdt.deriv, sub_zero] at hte
  have hbound : (g T - g 0) / T ≤ L := hte ▸ hdle
  have hle := (div_le_iff₀ hT').mp hbound
  have hg0 : g 0 = ε := by
    simp [g, h0, Real.sqrt_sq hε.le]
  have hgT : Real.sqrt (Y T) ≤ g T :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [hg0] at hle
  linarith

private def approxError (F : ModalLinearFlow) (ν k h : ℝ)
    (ψ : ℝ → ℂ) (N : ℕ) (t r : ℝ) : ℂ :=
  F.adjP ν k ψ t r - approxP k h ψ N t r

private lemma error_smooth (F : ModalLinearFlow)
    {ν k : ℝ} (hν : 0 < ν) (hk : k ≠ 0)
    {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) (h : ℝ) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiffOn ℝ ∞ (approxError F ν k h ψ N t) (Set.Ioo (0 : ℝ) 1) := by
  have hp : ContDiffOn ℝ ∞ (F.adjP ν k ψ t) (Set.Ioo (0 : ℝ) 1) := by
    exact (F.adjP_smooth hν hk hψ).comp
      (show ContDiffOn ℝ ∞ (fun y : ℝ => (t, y)) (Set.Ioo (0 : ℝ) 1) by fun_prop)
      (fun _ hy => ⟨ht, hy⟩)
  exact hp.sub (approxP_core hψ k h N t).1.contDiffOn

private lemma error_initial (F : ModalLinearFlow)
    {ν k : ℝ} (hν : 0 < ν) (hk : k ≠ 0)
    {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) (h : ℝ) (N : ℕ) :
    radL2Sq (approxError F ν k h ψ N 0) = 0 ∧
    radVkSq k (approxError F ν k h ψ N 0) = 0 := by
  have hz : ∀ r ∈ Set.Ioo (0 : ℝ) 1, approxError F ν k h ψ N 0 r = 0 := by
    intro r hr
    simp [approxError, F.adjP_zero_time hν hk hψ r hr, approxP_initial]
  have hd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv (approxError F ν k h ψ N 0) r = 0 := by
    intro r hr
    have he : approxError F ν k h ψ N 0 =ᶠ[𝓝 r] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
      exact hz y hy
    rw [he.deriv_eq]
    simp
  constructor
  · unfold radL2Sq
    have he : (fun r => ‖approxError F ν k h ψ N 0 r‖ ^ 2 * r) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      simp [hz r hr]
    rw [integral_congr_ae he, integral_zero]
  · unfold radVkSq
    have he : (fun r => (‖deriv (approxError F ν k h ψ N 0) r‖ ^ 2 +
        (r⁻¹ ^ 2 + k ^ 2) * ‖approxError F ν k h ψ N 0 r‖ ^ 2) * r) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      simp [hz r hr, hd r hr]
    rw [integral_congr_ae he, integral_zero]

private lemma error_integrable (F : ModalLinearFlow)
    {ν k : ℝ} (hν : 0 < ν) (hk : k ≠ 0)
    {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ) (h : ℝ) (N : ℕ)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r =>
      (‖deriv (approxError F ν k h ψ N t) r‖ ^ 2 +
        (r⁻¹ ^ 2 + k ^ 2) * ‖approxError F ν k h ψ N t r‖ ^ 2) * r)
      (Set.Ioo (0 : ℝ) 1) := by
  exact (F.adjP_error_L2_form (P_approx := approxP k h ψ N)
    (E := residual ν k (approxP k h ψ N))
    hν hk hψ (approxP_smooth hψ k h N) (approxP_inner_interval hψ k h N)
    (fun r _ => approxP_initial k h ψ N r) (fun _ _ _ _ => rfl) t ht).2.1

private lemma error_Vk_bound (F : ModalLinearFlow) (N : ℕ)
    {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0 : ℝ) ∉ K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) :
    ∃ C > 0, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      radVk k (approxError F (h ^ 3) k h ψ N (a / h)) ≤ C * h ^ N := by
  have ha₁ := ha₀.trans_le ha
  obtain ⟨C, hC, hres⟩ := residual_bounds hψ N hK ha₁
  obtain ⟨M, hM, hMb⟩ := compact_abs_bound hK
  let L := 2 * (2 * M * (a₁ * C) + C)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨a₁ * L, by positivity, ?_⟩
  intro k hk a hA h hh
  have hk0 : k ≠ 0 := fun he => hK0 (he ▸ hk)
  have hh0 := hh.1
  have ha0 := ha₀.trans_le hA.1
  have hν : 0 < h ^ 3 := by positivity
  let P := approxP k h ψ N
  let E := residual (h ^ 3) k P
  let e := approxError F (h ^ 3) k h ψ N
  let T := a / h
  have hT : 0 < T := div_pos ha0 hh0
  have hp : ContDiff ℝ ∞ (Function.uncurry P) := approxP_smooth hψ k h N
  have hs : ∃ δ > 0, δ < 1 / 2 ∧ ∀ t ≥ 0, tsupport (P t) ⊆ Set.Icc δ (1 - δ) :=
    approxP_inner_interval hψ k h N
  have hi : ∀ r ∈ Set.Ioo (0 : ℝ) 1, P 0 r = ψ r :=
    fun r _ => approxP_initial k h ψ N r
  have heq : ∀ t > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      E t r = deriv (fun s => P s r) t - ((h ^ 3 : ℝ) : ℂ) * radDk k (P t) r +
        Complex.I * (radBaseB k r : ℂ) * P t r := fun _ _ _ _ => rfl
  have he0 := error_initial F hν hk0 hψ h N
  have htime : ∀ t ≤ T, h * t ≤ a₁ := by
    intro t ht
    have hta : t * h ≤ a := (le_div_iff₀ hh0).mp ht
    linarith [hA.2]
  have hB : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |radBaseB' k r| ≤ 2 * M := by
    intro r hr
    rw [radBaseB', abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hr.1]
    calc
      _ ≤ 2 * M * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (hMb k hk) (by norm_num))
        hr.2.le hr.1.le (by positivity)
      _ = _ := mul_one _
  have hL2 : ∀ t ∈ Set.Icc (0 : ℝ) T, radL2 (e t) ≤ a₁ * C * h ^ (N + 1) := by
    intro t ht
    have hb : radL2 (e t) ≤ t * (C * h ^ (N + 2)) := by
      apply sqrt_energy_bound (Y := fun s => radL2Sq (e s)) ht.1 (by positivity)
      · exact F.adjP_error_L2_cont hν hk0 hψ hp hs hi
      · exact he0.1
      · exact fun s _ => l2sq_nonneg (e s)
      · intro s hst
        obtain ⟨hel, _, hd⟩ :=
          F.adjP_error_L2_form hν hk0 hψ hp hs hi heq s hst.1
        obtain ⟨hEl, _, hEi, _⟩ := hres k hk h hh s hst.1.le
          (htime s (hst.2.le.trans ht.2))
        refine ⟨_, hd, ?_⟩
        have hbound := l2_form_bound (k := k) hν hel hEi
        have hmul := mul_le_mul_of_nonneg_right hEl (l2_nonneg (e s))
        change _ ≤ 2 * (C * h ^ (N + 2)) * radL2 (e s)
        rw [mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (hbound.trans hmul) (by norm_num)
    calc
      _ ≤ t * (C * h ^ (N + 2)) := hb
      _ = (h * t) * C * h ^ (N + 1) := by rw [pow_succ h (N + 1)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (htime t ht.2) hC.le) (by positivity)
  have hv : radVk k (e T) ≤ T * (L * h ^ (N + 1)) := by
    apply sqrt_energy_bound (Y := fun s => radVkSq k (e s)) hT.le (by positivity)
    · exact F.adjP_error_Vk_cont hν hk0 hψ hp hs hi
    · exact he0.2
    · exact fun s _ => vksq_nonneg k (e s)
    · intro s hst
      obtain ⟨hel, hev, _⟩ := F.adjP_error_L2_form hν hk0 hψ hp hs hi heq s hst.1
      obtain ⟨_, hd⟩ := F.adjP_error_Vk_form hν hk0 hψ hp hs hi heq s hst.1
      obtain ⟨_, hEv, _, hEi⟩ := hres k hk h hh s hst.1.le (htime s hst.2.le)
      have hes := error_smooth F hν hk0 hψ h N hst.1.le
      have hbound := vk_form_bound hν (by positivity : 0 ≤ 2 * M) hB hes hel hev hEi
      have hle : 2 * (2 * M * radL2 (e s) + radVk k (E s)) ≤ L * h ^ (N + 1) := by
        calc
          _ ≤ 2 * (2 * M * (a₁ * C * h ^ (N + 1)) + C * h ^ (N + 1)) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left
                (hL2 s ⟨hst.1.le, hst.2.le⟩) (by positivity)) hEv) (by norm_num)
          _ = _ := by unfold L; ring
      have hmul := mul_le_mul_of_nonneg_right hle (vk_nonneg k (e s))
      refine ⟨_, hd, ?_⟩
      change _ ≤ 2 * (L * h ^ (N + 1)) * radVk k (e s)
      rw [mul_assoc (2 : ℝ) (L * h ^ (N + 1))]
      exact mul_le_mul_of_nonneg_left (hbound.trans hmul) (by norm_num)
  calc
    _ ≤ T * (L * h ^ (N + 1)) := hv
    _ = a * L * h ^ N := by
      unfold T
      rw [pow_succ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA.2 hL.le) (by positivity)

private lemma exp_small_power (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      Real.exp (-(c / h ^ 2)) ≤ C * h ^ N := by
  let d := c / ((N : ℝ) + 1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(d⁻¹) ^ (N + 1), by positivity, ?_⟩
  intro h hh
  have hh0 := hh.1
  have hx : d / h ≤ d / h ^ 2 := by
    apply div_le_div_of_nonneg_left hd.le (by positivity)
    nlinarith [hh.2]
  have he : d / h ≤ Real.exp (d / h ^ 2) :=
    hx.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hi : Real.exp (-(d / h ^ 2)) ≤ d⁻¹ * h := by
    rw [Real.exp_neg]
    calc
      _ ≤ (d / h)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 he
      _ = _ := by field_simp
  have hde : -(c / h ^ 2) = ((N + 1 : ℕ) : ℝ) * (-(d / h ^ 2)) := by
    unfold d
    push_cast
    field_simp
  rw [hde, Real.exp_natCast_mul]
  calc
    _ ≤ (d⁻¹ * h) ^ (N + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hi _
    _ = (d⁻¹) ^ (N + 1) * h ^ (N + 1) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hh0.le hh.2 (by omega)) (by positivity)

private lemma cutoff_core {ζ : ℝ → ℝ} (hζ : IsRealRadialCore ζ)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Set.Ioo (0 : ℝ) 1)) :
    IsRadialCore (fun r => (ζ r : ℂ) * f r) := by
  have hz : ∀ r, r ∉ tsupport ζ → ζ r = 0 := by
    intro r hr
    by_contra h
    exact hr (subset_closure (show r ∈ Function.support ζ from h))
  have hs : tsupport (fun r => (ζ r : ℂ) * f r) ⊆ tsupport ζ := by
    apply closure_minimal _ (isClosed_tsupport ζ)
    intro r hr
    by_contra h
    exact hr (by simp [hz r h])
  refine ⟨?_, hζ.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hζ.2.2⟩
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r ∈ tsupport ζ
  · have hfr := (hf r (hζ.2.2 hr)).contDiffAt (isOpen_Ioo.mem_nhds (hζ.2.2 hr))
    have hzr : ContDiff ℝ ∞ (fun y => (ζ y : ℂ)) := by
      have := hζ.1
      fun_prop
    exact hzr.contDiffAt.mul hfr
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hr] with y hy
    simp [hz y hy]

private lemma radDk_continuous_core {f : ℝ → ℂ} (hf : IsRadialCore f) (k : ℝ) :
    Continuous (radDk k f) := by
  have hf' : ContDiff ℝ ∞ (deriv f) := smooth_deriv hf.1
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := smooth_deriv hf'
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst r
    have h0 : (0 : ℝ) ∉ tsupport f := fun hm => lt_irrefl _ (hf.2.2 hm).1
    have hz : ∀ y, y ∉ tsupport f → f y = 0 := fun _ hy => core_zero_off hy
    have hz' : ∀ y, y ∉ tsupport f → deriv f y = 0 :=
      fun _ hy => deriv_zero_off hz hy
    have he : radDk k f =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h0] with y hy
      simp [radDk, hz y hy, hz' y hy, deriv_zero_off hz' hy]
    rw [ContinuousAt, he.eq_of_nhds]
    exact tendsto_const_nhds.congr' he.symm
  · unfold radDk
    have h₁ := hf.1.continuous.continuousAt (x := r)
    have h₂ := hf'.continuous.continuousAt (x := r)
    have h₃ := hf''.continuous.continuousAt (x := r)
    fun_prop (disch := assumption)

private lemma radFk_continuous_core {f : ℝ → ℂ} (hf : IsRadialCore f) (k : ℝ) :
    Continuous (radFk k f) := by
  have hf' : ContDiff ℝ ∞ (deriv f) := smooth_deriv hf.1
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst r
    have h0 : (0 : ℝ) ∉ tsupport f := fun hm => lt_irrefl _ (hf.2.2 hm).1
    have hz : ∀ y, y ∉ tsupport f → f y = 0 := fun _ hy => core_zero_off hy
    have he : radFk k f =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h0] with y hy
      simp [radFk, hz y hy, deriv_zero_off hz hy]
    rw [ContinuousAt, he.eq_of_nhds]
    exact tendsto_const_nhds.congr' he.symm
  · unfold radFk radBaseB' radBaseB''
    have h₁ := hf.1.continuous.continuousAt (x := r)
    have h₂ := hf'.continuous.continuousAt (x := r)
    fun_prop (disch := assumption)

private lemma pair_integrable {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IntegrableOn (fun r => f r * g r * (r : ℂ)) (Set.Ioo (0 : ℝ) 1) := by
  have hc : Continuous (fun r => f r * g r * (r : ℂ)) := by fun_prop
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma pair_D_sub {R f g : ℝ → ℂ}
    (hR : IsRadialCore R) (hf : IsRadialCore f) (hg : IsRadialCore g) (k : ℝ) :
    radPair R (radDk k f) - radPair R (radDk k g) =
      radPair R (radDk k (fun y => f y - g y)) := by
  unfold radPair
  rw [← integral_sub (pair_integrable hR.1.continuous (radDk_continuous_core hf k))
    (pair_integrable hR.1.continuous (radDk_continuous_core hg k))]
  apply integral_congr_ae
  filter_upwards with r
  rw [radDk_sub hf.1 hg.1]
  ring

private lemma operator_approximation (F : ModalLinearFlow) (N : ℕ)
    {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0 : ℝ) ∉ K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) :
    ∃ C > 0, ∃ ν₀ > 0,
      ∀ ν ∈ Set.Ioo (0 : ℝ) ν₀, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁,
      ∀ R : ℝ → ℂ, IsRadialCore R →
        let h := ν ^ (1 / 3 : ℝ)
        ‖radPair (F.solR ν k R (a / h)) (radDk k ψ) -
          radPair R (radDk k (approxP k h ψ N (a / h)))‖ ≤
          C * h ^ N * modalHk R (modalZ k R) := by
  obtain ⟨ζ, hζ, hone⟩ := exists_cutoff hψ
  obtain ⟨c, hc, C₁, hC₁, ν₁, hν₁, hloc⟩ :=
    lemma_2_1_localized_adjoint_proof F hψ hζ hone hK hK0 ha₀ ha
  obtain ⟨C₂, hC₂, hcut⟩ := radVk_mul_cutoff_le hζ hK hK0
  obtain ⟨C₃, hC₃, herr⟩ := error_Vk_bound F N hψ hK hK0 ha₀ ha
  obtain ⟨C₄, hC₄, hexp⟩ := exp_small_power N hc
  obtain ⟨M, hM, hMb⟩ := compact_abs_bound hK
  refine ⟨C₁ * C₄ + M * C₂ * C₃, by positivity,
    min ν₁ 1, lt_min hν₁ zero_lt_one, ?_⟩
  intro ν hν k hk a hA R hR
  let h := ν ^ (1 / 3 : ℝ)
  let T := a / h
  let H := modalHk R (modalZ k R)
  let P := approxP k h ψ N T
  let Q := fun r => (ζ r : ℂ) * F.adjP ν k ψ T r
  let e := approxError F ν k h ψ N T
  have hh0 : 0 < h := cubeRoot_pos hν.1
  have hh1 : h ≤ 1 := cubeRoot_le_one hν.1 (hν.2.le.trans (min_le_right _ _))
  have hh : h ∈ Set.Ioc (0 : ℝ) 1 := ⟨hh0, hh1⟩
  have hh3 : h ^ 3 = ν := cubeRoot_cube hν.1
  have hk0 : k ≠ 0 := fun he => hK0 (he ▸ hk)
  have hT : 0 < T := div_pos (ha₀.trans_le hA.1) hh0
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hP : IsRadialCore P := approxP_core hψ k h N T
  have hQ : IsRadialCore Q := by
    apply cutoff_core hζ
    exact (F.adjP_smooth hν.1 hk0 hψ).comp
      (show ContDiffOn ℝ ∞ (fun r : ℝ => (T, r)) (Set.Ioo (0 : ℝ) 1) by fun_prop)
      (fun _ hr => ⟨hT.le, hr⟩)
  have hes : ContDiffOn ℝ ∞ e (Set.Ioo (0 : ℝ) 1) :=
    error_smooth F hν.1 hk0 hψ h N hT.le
  have hei := error_integrable F hν.1 hk0 hψ h N hT
  have hecore : IsRadialCore (fun r => (ζ r : ℂ) * e r) := cutoff_core hζ hes
  have hev : radVk k e ≤ C₃ * h ^ N := by
    have hw := herr k hk a hA h hh
    rw [hh3] at hw
    exact hw
  have hce : radVk k (fun r => (ζ r : ℂ) * e r) ≤ C₂ * (C₃ * h ^ N) :=
    (hcut k hk e hes hei).trans (mul_le_mul_of_nonneg_left hev hC₂.le)
  have hdiff : (fun r => Q r - P r) = (fun r => (ζ r : ℂ) * e r) := by
    funext r
    dsimp [Q, P, e, approxError]
    rw [mul_sub, cutoff_approxP hone]
  have hpair : ‖radPair R (radDk k Q) - radPair R (radDk k P)‖ ≤
      M * C₂ * C₃ * h ^ N * H := by
    rw [pair_D_sub hR hQ hP, hdiff]
    calc
      _ ≤ |k| * H * radVk k (fun r => (ζ r : ℂ) * e r) :=
        radPair_radDk_le hk0 hR hecore
      _ ≤ M * H * (C₂ * (C₃ * h ^ N)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hMb k hk) hH)
          hce (vk_nonneg _ _) (by positivity)
      _ = _ := by ring
  have hl : ‖radPair (F.solR ν k R T) (radDk k ψ) - radPair R (radDk k Q)‖ ≤
      C₁ * C₄ * h ^ N * H := by
    have hw := hloc ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩ k hk a hA R hR
    calc
      _ ≤ C₁ * Real.exp (-(c / h ^ 2)) * H := hw
      _ ≤ C₁ * (C₄ * h ^ N) * H :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hexp h hh) hC₁.le) hH
      _ = _ := by ring
  change ‖radPair (F.solR ν k R T) (radDk k ψ) - radPair R (radDk k P)‖ ≤
    (C₁ * C₄ + M * C₂ * C₃) * h ^ N * H
  calc
    _ ≤ ‖radPair (F.solR ν k R T) (radDk k ψ) - radPair R (radDk k Q)‖ +
        ‖radPair R (radDk k Q) - radPair R (radDk k P)‖ :=
      by
        simpa only [dist_eq_norm] using
          dist_triangle (radPair (F.solR ν k R T) (radDk k ψ))
            (radPair R (radDk k Q)) (radPair R (radDk k P))
    _ ≤ C₁ * C₄ * h ^ N * H + M * C₂ * C₃ * h ^ N * H := add_le_add hl hpair
    _ = _ := by ring

private def ratioSet (k : ℝ) (J : (ℝ → ℂ) → ℂ) : Set ℝ :=
  {x | ∃ R : ℝ → ℂ, IsRadialCore R ∧ modalHk R (modalZ k R) ≠ 0 ∧
    x = ‖J R‖ / modalHk R (modalZ k R)}

private lemma ratioSet_comparison {k C : ℝ} (hC : 0 ≤ C)
    {J L : (ℝ → ℂ) → ℂ}
    (hb : BddAbove (ratioSet k L))
    (hjl : ∀ R, IsRadialCore R →
      ‖J R - L R‖ ≤ C * modalHk R (modalZ k R)) :
    |sSup (ratioSet k J) - sSup (ratioSet k L)| ≤ C := by
  have hratio : ∀ R, IsRadialCore R → modalHk R (modalZ k R) ≠ 0 →
      |‖J R‖ / modalHk R (modalZ k R) - ‖L R‖ / modalHk R (modalZ k R)| ≤ C := by
    intro R hR hH
    have hp : 0 < modalHk R (modalZ k R) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hH)
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact (abs_norm_sub_norm_le _ _).trans (hjl R hR)
  by_cases he : (ratioSet k L).Nonempty
  · obtain ⟨x, R, hR, hH, hx⟩ := he
    have heJ : (ratioSet k J).Nonempty :=
      ⟨_, R, hR, hH, rfl⟩
    have heL : (ratioSet k L).Nonempty :=
      ⟨x, R, hR, hH, hx⟩
    have hup : ∀ y ∈ ratioSet k J, y ≤ sSup (ratioSet k L) + C := by
      rintro y ⟨f, hf, hn, rfl⟩
      have hv := le_csSup hb
        (show ‖L f‖ / modalHk f (modalZ k f) ∈ ratioSet k L from ⟨f, hf, hn, rfl⟩)
      linarith [(abs_le.mp (hratio f hf hn)).2]
    have hbJ : BddAbove (ratioSet k J) := ⟨_, hup⟩
    have hj := csSup_le heJ hup
    have hl : sSup (ratioSet k L) ≤ sSup (ratioSet k J) + C := by
      apply csSup_le heL
      rintro y ⟨f, hf, hn, rfl⟩
      have hv := le_csSup hbJ
        (show ‖J f‖ / modalHk f (modalZ k f) ∈ ratioSet k J from ⟨f, hf, hn, rfl⟩)
      linarith [(abs_le.mp (hratio f hf hn)).1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have heJ : ratioSet k J = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨f, hf, hn, _⟩
      exact he ⟨_, f, hf, hn, rfl⟩
    rw [heJ, Set.not_nonempty_iff_eq_empty.mp he, sub_self, abs_zero]
    exact hC

private lemma modalOpNorm_comparison (F : ModalLinearFlow)
    {ν k a C : ℝ} {ψ f : ℝ → ℂ} (hk : k ≠ 0)
    (hf : IsRadialCore f) (hC : 0 ≤ C)
    (hop : ∀ R, IsRadialCore R →
      ‖radPair (F.solR ν k R (a / ν ^ (1 / 3 : ℝ))) (radDk k ψ) -
        radPair R (radDk k f)‖ ≤ C * modalHk R (modalZ k R)) :
    |modalOpNorm ν k a ψ F - |k| * radVk k f| ≤ C := by
  let J := fun R => radPair (F.solR ν k R (a / ν ^ (1 / 3 : ℝ))) (radDk k ψ)
  let L := fun R => radPair R (radDk k f)
  have hb : BddAbove (ratioSet k L) := by
    refine ⟨|k| * radVk k f, ?_⟩
    rintro y ⟨R, hR, hn, rfl⟩
    have hp : 0 < modalHk R (modalZ k R) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ |k| * modalHk R (modalZ k R) * radVk k f := radPair_radDk_le hk hR hf
      _ = _ := by ring
  have he : sSup (ratioSet k L) = |k| * radVk k f :=
    radPair_radDk_dual_norm hk hf
  rw [← he]
  exact ratioSet_comparison (J := J) hC hb hop

private lemma energy_difference_bound
    {A B D : ℝ → ℝ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hiA : IntegrableOn A (Set.Ioo (0 : ℝ) 1))
    (hiB : IntegrableOn B (Set.Ioo (0 : ℝ) 1))
    (hiD : IntegrableOn D (Set.Ioo (0 : ℝ) 1))
    (heA : (∫ r in Set.Ioo (0 : ℝ) 1, A r) = a ^ 2)
    (heB : (∫ r in Set.Ioo (0 : ℝ) 1, B r) = b ^ 2)
    (heD : (∫ r in Set.Ioo (0 : ℝ) 1, D r) = c ^ 2)
    (hp : ∀ t > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      t * |A r - B r - D r| ≤ D r + t ^ 2 * B r) :
    |a - b| ≤ c := by
  let g : ℝ → ℝ := fun r => A r - B r - D r
  have hy : (∫ r in Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * |g r|) ≤ c * b := by
    apply integral_young_bound hc hb hiD hiB heD.le heB.le
    intro t ht r hr
    calc
      _ = t * |A r - B r - D r| := by unfold g; ring
      _ ≤ _ := hp t ht r hr
  rw [integral_const_mul] at hy
  have hab : |∫ r in Set.Ioo (0 : ℝ) 1, g r| ≤
      ∫ r in Set.Ioo (0 : ℝ) 1, |g r| := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm g
        (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)))
  have he : (∫ r in Set.Ioo (0 : ℝ) 1, g r) = a ^ 2 - b ^ 2 - c ^ 2 := by
    unfold g
    have hi : IntegrableOn (fun r => A r - B r) (Set.Ioo (0 : ℝ) 1) := hiA.sub hiB
    rw [integral_sub hi hiD, integral_sub hiA hiB, heA, heB, heD]
  rw [he] at hab
  have hx : |a ^ 2 - b ^ 2 - c ^ 2| ≤ 2 * c * b := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have h₁ : a ≤ b + c := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a + (b + c) by linarith)]
  have h₂ : b - c ≤ a := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < b - c + a by linarith)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma phase_point_bound (x y : ℂ) {z r t : ℝ}
    (hz : 0 ≤ z) (hr : 0 ≤ r) (ht : 0 < t) :
    t * |(‖x - y‖ ^ 2 + z) * r - ‖y‖ ^ 2 * r -
      (‖x‖ ^ 2 + z) * r| ≤
      (‖x‖ ^ 2 + z) * r + t ^ 2 * (‖y‖ ^ 2 * r) := by
  have hu : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := by
    rw [sub_eq_add_neg]
    simpa only [norm_neg] using norm_add_le x (-y)
  have hl := abs_norm_sub_norm_le x y
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at h₂
  have h₃ : |‖x - y‖ ^ 2 - ‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * ‖x‖ * ‖y‖ :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h₄ : t * (2 * ‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 + z + t ^ 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - t * ‖y‖)]
  rw [show (‖x - y‖ ^ 2 + z) * r - ‖y‖ ^ 2 * r -
      (‖x‖ ^ 2 + z) * r = (‖x - y‖ ^ 2 - ‖y‖ ^ 2 - ‖x‖ ^ 2) * r by ring,
    abs_mul, abs_of_nonneg hr, ← mul_assoc, ← mul_assoc (t ^ 2), ← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₃ ht.le).trans h₄) hr

private lemma phase_density_difference (f : ℝ → ℂ) (k h a : ℝ)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    t * |phaseDensity k h a f r - phaseDensity k 0 a f r -
      phaseDensity k h 0 f r| ≤
      phaseDensity k h 0 f r + t ^ 2 * phaseDensity k 0 a f r := by
  have hw := phase_point_bound ((h : ℂ) * deriv f r)
    (Complex.I * (a : ℂ) * (radBaseB' k r : ℂ) * f r)
    (z := (r⁻¹ ^ 2 + k ^ 2) * ‖(h : ℂ) * f r‖ ^ 2)
    (by positivity) hr.le ht
  simpa only [phaseDensity, Complex.ofReal_zero, zero_mul, mul_zero,
    zero_sub, sub_zero, norm_neg, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero] using hw

private lemma phase_density_zero (f : ℝ → ℂ) (k h r : ℝ) :
    phaseDensity k h 0 f r = h ^ 2 *
      ((‖deriv f r‖ ^ 2 + (r⁻¹ ^ 2 + k ^ 2) * ‖f r‖ ^ 2) * r) := by
  simp only [phaseDensity, Complex.ofReal_zero, mul_zero, zero_mul,
    sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma leading_Vk_estimate {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {K : Set ℝ} (hK : IsCompact K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (_ha : a₀ ≤ a₁) :
    ∃ C > 0, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |h * radVk k (approxP k h ψ 0 (a / h)) -
        a * radL2 (fun r => ((radBaseB' k r * expFactor k a r : ℝ) : ℂ) * ψ r)| ≤
          C * h := by
  let S := K ×ˢ Set.Icc a₀ a₁
  have hS : IsCompact S := hK.prod isCompact_Icc
  let f : (ℝ × ℝ) → ℝ → ℂ := fun x => coeffA x.1 ψ 0 x.2
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (coeffA_smooth hψ 0).comp
      (show ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
        (y.1.1, y.1.2, y.2)) by fun_prop)
  have hz : ∀ x r, r ∉ tsupport ψ → f x r = 0 :=
    fun x => coeffA_zero_off x.1 ψ 0 x.2
  have hb (p q : ℝ) :
      ∃ C > 0, ∀ x ∈ S,
        IntegrableOn (phaseDensity x.1 p q (f x)) (Set.Ioo (0 : ℝ) 1) ∧
        (∫ r in Set.Ioo (0 : ℝ) 1, phaseDensity x.1 p q (f x) r) ≤ C ^ 2 := by
    apply compact_density_bound hS
      (G := fun x => phaseDensity x.1 p q (f x))
    exact phaseDensity_continuous hψ hf hz
      (k := fun x => x.1) (p := fun _ => p) (q := fun _ => q)
      continuous_fst continuous_const continuous_const
  obtain ⟨C, hC, hbound⟩ := hb 1 0
  refine ⟨C, hC, ?_⟩
  intro k hk a hA h hh
  have hh0 := hh.1
  have ha0 := ha₀.trans_le hA.1
  have hx : (k, a) ∈ S := ⟨hk, hA⟩
  let u := coeffA k ψ 0 a
  let P := approxP k h ψ 0 (a / h)
  let v := fun r => ((radBaseB' k r * expFactor k a r : ℝ) : ℂ) * ψ r
  have hu : ContDiff ℝ ∞ u := (coeffA_core hψ k 0 a).1
  have htime : h * (a / h) = a := by field_simp
  have heP : P = fun r => (1 : ℂ) * (wave k (a / h) r * u r) := by
    funext r
    unfold P u
    rw [approxP_zero]
    simp only [approxTerm, pow_zero, htime]
  have hi (p q : ℝ) :
      IntegrableOn (phaseDensity k p q u) (Set.Ioo (0 : ℝ) 1) := by
    obtain ⟨_, _, hw⟩ := hb p q
    exact (hw (k, a) hx).1
  have hV : radVk k u ≤ C := by
    have hw : (∫ r in Set.Ioo (0 : ℝ) 1, phaseDensity k 1 0 u r) ≤ C ^ 2 :=
      (hbound (k, a) hx).2
    simp only [phase_density_zero, one_pow, one_mul] at hw
    exact Real.sqrt_le_iff.mpr ⟨hC.le, hw⟩
  have hEA : (∫ r in Set.Ioo (0 : ℝ) 1, phaseDensity k h a u r) =
      (h * radVk k P) ^ 2 := by
    rw [mul_pow, vk_sq]
    unfold radVkSq
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    have hw := wave_density hu k (a / h) 1 h r
    dsimp only at hw
    rw [htime, one_pow, one_mul] at hw
    rw [heP]
    simpa only [Complex.ofReal_one] using hw.symm
  have hEB : (∫ r in Set.Ioo (0 : ℝ) 1, phaseDensity k 0 a u r) =
      (a * radL2 v) ^ 2 := by
    rw [mul_pow, l2_sq]
    unfold radL2Sq
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    have hv : (radBaseB' k r : ℂ) * u r = v r := by
      unfold u v
      rw [coeffA, Complex.ofReal_mul]
      unfold expFactor
      ring
    have he : Complex.I * (a : ℂ) * (radBaseB' k r : ℂ) * u r =
        Complex.I * (a : ℂ) * v r := by rw [mul_assoc, hv]
    simp only [phaseDensity, Complex.ofReal_zero, zero_mul, zero_sub,
      norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
      norm_neg, he, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, mul_pow]
    ring
  have hED : (∫ r in Set.Ioo (0 : ℝ) 1, phaseDensity k h 0 u r) =
      (h * radVk k u) ^ 2 := by
    simp only [phase_density_zero, integral_const_mul, mul_pow, vk_sq, radVkSq]
  have hcmp : |h * radVk k P - a * radL2 v| ≤ h * radVk k u := by
    apply energy_difference_bound
      (mul_nonneg hh0.le (vk_nonneg k P))
      (mul_nonneg ha0.le (l2_nonneg v))
      (mul_nonneg hh0.le (vk_nonneg k u))
      (hi h a) (hi 0 a) (hi h 0) hEA hEB hED
    intro t ht r hr
    exact phase_density_difference u k h a ht hr.1
  exact hcmp.trans ((mul_le_mul_of_nonneg_left hV hh0.le).trans_eq (mul_comm h C))

/-- Proof of **Theorem 1.1, equation `(1.4)`** (sharp leading operator norm). -/
theorem theorem_1_1_sharp_norm_proof (F : ModalLinearFlow)
    {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0 : ℝ) ∉ K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) :
    ∃ C > 0, ∃ ν₀ > 0,
      ∀ ν ∈ Set.Ioo (0 : ℝ) ν₀, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁,
        let h := ν ^ (1 / 3 : ℝ)
        |h * modalOpNorm ν k a ψ F -
          |k| * a * radL2 (fun r => ((radBaseB' k r * expFactor k a r : ℝ) : ℂ) * ψ r)| ≤
          C * h := by
  obtain ⟨C₁, hC₁, ν₁, hν₁, hop⟩ :=
    operator_approximation F 0 hψ hK hK0 ha₀ ha
  obtain ⟨C₂, hC₂, hlead⟩ := leading_Vk_estimate hψ hK ha₀ ha
  obtain ⟨M, hM, hMb⟩ := compact_abs_bound hK
  refine ⟨C₁ + M * C₂, by positivity, min ν₁ 1, lt_min hν₁ zero_lt_one, ?_⟩
  intro ν hν k hk a hA
  let h := ν ^ (1 / 3 : ℝ)
  let P := approxP k h ψ 0 (a / h)
  let L := radL2 (fun r => ((radBaseB' k r * expFactor k a r : ℝ) : ℂ) * ψ r)
  have hh0 : 0 < h := cubeRoot_pos hν.1
  have hh1 : h ≤ 1 := cubeRoot_le_one hν.1 (hν.2.le.trans (min_le_right _ _))
  have hk0 : k ≠ 0 := fun he => hK0 (he ▸ hk)
  have hcmp : |modalOpNorm ν k a ψ F - |k| * radVk k P| ≤ C₁ := by
    apply modalOpNorm_comparison F hk0 (approxP_core hψ k h 0 (a / h)) hC₁.le
    intro R hR
    have hw := hop ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩ k hk a hA R hR
    simpa only [pow_zero, mul_one] using hw
  have hlead' : |h * radVk k P - a * L| ≤ C₂ * h :=
    hlead k hk a hA h ⟨hh0, hh1⟩
  change |h * modalOpNorm ν k a ψ F - |k| * a * L| ≤ (C₁ + M * C₂) * h
  calc
    _ = |h * (modalOpNorm ν k a ψ F - |k| * radVk k P) +
        |k| * (h * radVk k P - a * L)| := by congr 1; ring
    _ ≤ |h * (modalOpNorm ν k a ψ F - |k| * radVk k P)| +
        |(|k|) * (h * radVk k P - a * L)| := abs_add_le _ _
    _ = h * |modalOpNorm ν k a ψ F - |k| * radVk k P| +
        |k| * |h * radVk k P - a * L| := by
      rw [abs_mul, abs_mul, abs_of_pos hh0, abs_abs]
    _ ≤ h * C₁ + M * (C₂ * h) := add_le_add
      (mul_le_mul_of_nonneg_left hcmp hh0.le)
      (mul_le_mul (hMb k hk) hlead' (abs_nonneg _) hM.le)
    _ = _ := by ring

private def oscAmplitude (k a h : ℝ) (χ : ℝ → ℂ) (r : ℝ) : ℂ :=
  (-(a ^ 2 : ℂ)) * ((radBaseB' k r ^ 2 : ℝ) : ℂ) * χ r +
    Complex.I * (a : ℂ) * (h : ℂ) * radFk k χ r +
    (h : ℂ) ^ 2 * radDk k χ r

private lemma oscAmplitude_continuous {χ : ℝ → ℂ} (hχ : IsRadialCore χ)
    (k a h : ℝ) : Continuous (oscAmplitude k a h χ) := by
  have hc := hχ.1.continuous
  have hF := radFk_continuous_core hχ k
  have hD := radDk_continuous_core hχ k
  unfold oscAmplitude radBaseB'
  fun_prop

private lemma oscDataR_wave (k a h : ℝ) (χ : ℝ → ℂ) :
    oscDataR k a h χ = fun r => (h : ℂ) * (wave k (-(a / h)) r * χ r) := by
  funext r
  unfold oscDataR wave
  have he : -Complex.I * ((radBaseB k r * -(a / h) : ℝ) : ℂ) =
      Complex.I * ((a * radBaseB k r / h : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he]
  ring

private lemma wave_cancel (k t r : ℝ) : wave k (-t) r * wave k t r = 1 := by
  unfold wave
  rw [← Complex.exp_add]
  have he : -Complex.I * ((radBaseB k r * -t : ℝ) : ℂ) +
      -Complex.I * ((radBaseB k r * t : ℝ) : ℂ) = 0 := by
    push_cast
    ring
  rw [he, Complex.exp_zero]

private lemma oscDataR_conjugation {χ : ℝ → ℂ} (hχ : IsRadialCore χ)
    (k a : ℝ) {h : ℝ} (hh : h ≠ 0) (r : ℝ) :
    (h : ℂ) * radDk k (oscDataR k a h χ) r * wave k (a / h) r =
      oscAmplitude k a h χ r := by
  have hw : ContDiff ℝ ∞ (wave k (-(a / h))) := by
    unfold wave radBaseB radBaseV
    fun_prop
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [oscDataR_wave, radDk_const_mul (hw.mul hχ.1), wave_radDk hχ.1]
  calc
    _ = (wave k (-(a / h)) r * wave k (a / h) r) *
        ((h : ℂ) ^ 2 * (radDk k χ r -
          Complex.I * ((-(a / h) : ℝ) : ℂ) * radFk k χ r -
          ((-(a / h) : ℝ) : ℂ) ^ 2 * ((radBaseB' k r ^ 2 : ℝ) : ℂ) * χ r)) := by ring
    _ = _ := by
      rw [wave_cancel, one_mul]
      unfold oscAmplitude
      push_cast
      field_simp; ring

private lemma pair_approxP_osc {ψ χ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    (hχ : IsRadialCore χ) (N : ℕ) (k a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (h : ℂ) * radPair (oscDataR k a h χ) (radDk k (approxP k h ψ N (a / h))) =
      ∑ j ∈ Finset.range (N + 1), (h : ℂ) ^ j *
        radPair (oscAmplitude k a h χ) (coeffA k ψ j a) := by
  rw [radPair_radDk_symm (oscDataR_isRadialCore hh hχ)
    (approxP_core hψ k h N (a / h))]
  have htime : h * (a / h) = a := by field_simp
  have hi : ∀ j ∈ Finset.range (N + 1),
      IntegrableOn (fun r => (h : ℂ) ^ j *
        (oscAmplitude k a h χ r * coeffA k ψ j a r * (r : ℂ)))
        (Set.Ioo (0 : ℝ) 1) := by
    intro j _
    exact (pair_integrable (oscAmplitude_continuous hχ k a h)
      (coeffA_core hψ k j a).1.continuous).const_mul _
  unfold radPair
  rw [← integral_const_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards with r
  change (h : ℂ) * (radDk k (oscDataR k a h χ) r *
    (wave k (a / h) r *
      ∑ j ∈ Finset.range (N + 1), (h : ℂ) ^ j * coeffA k ψ j (h * (a / h)) r) *
        (r : ℂ)) = _
  rw [htime]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← oscDataR_conjugation hχ k a hh r]
  ring

/-- Proof of **Theorem 1.1, equation `(3.3)`** (arbitrary-order expansion). -/
theorem theorem_1_1_expansion_proof (F : ModalLinearFlow) (N : ℕ)
    {ψ χ : ℝ → ℂ} (hψ : IsRadialCore ψ) (hχ : IsRadialCore χ)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0 : ℝ) ∉ K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) :
    ∃ C > 0, ∃ ν₀ > 0,
      ∀ ν ∈ Set.Ioo (0 : ℝ) ν₀, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁,
        let h := ν ^ (1 / 3 : ℝ)
        let R₀ := oscDataR k a h χ
        ‖(h : ℂ) * radPair (F.solR ν k R₀ (a / h)) (radDk k ψ) -
          ∑ j ∈ Finset.range (N + 1), (h : ℂ) ^ j *
            radPair (fun r => (-(a ^ 2 : ℂ)) * ((radBaseB' k r ^ 2 : ℝ) : ℂ) * χ r +
              Complex.I * (a : ℂ) * (h : ℂ) * radFk k χ r +
              (h : ℂ) ^ 2 * radDk k χ r) (coeffA k ψ j a)‖ ≤
          C * h ^ (N + 1) := by
  obtain ⟨C₁, hC₁, ν₁, hν₁, hop⟩ :=
    operator_approximation F N hψ hK hK0 ha₀ ha
  obtain ⟨C₂, hC₂, hosc⟩ := oscDataR_modalHk_bound hχ hK hK0 ha₀ ha
  refine ⟨C₁ * C₂, by positivity, min ν₁ 1, lt_min hν₁ zero_lt_one, ?_⟩
  intro ν hν k hk a hA
  let h := ν ^ (1 / 3 : ℝ)
  let R := oscDataR k a h χ
  have hh0 : 0 < h := cubeRoot_pos hν.1
  have hh1 : h ≤ 1 := cubeRoot_le_one hν.1 (hν.2.le.trans (min_le_right _ _))
  have hR : IsRadialCore R := oscDataR_isRadialCore hh0.ne' hχ
  have hH : modalHk R (modalZ k R) ≤ C₂ := hosc k hk a hA h ⟨hh0, hh1⟩
  have hb : ‖radPair (F.solR ν k R (a / h)) (radDk k ψ) -
      radPair R (radDk k (approxP k h ψ N (a / h)))‖ ≤
      C₁ * h ^ N * modalHk R (modalZ k R) :=
    hop ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩ k hk a hA R hR
  change ‖(h : ℂ) * radPair (F.solR ν k R (a / h)) (radDk k ψ) -
      ∑ j ∈ Finset.range (N + 1), (h : ℂ) ^ j *
        radPair (oscAmplitude k a h χ) (coeffA k ψ j a)‖ ≤ C₁ * C₂ * h ^ (N + 1)
  rw [← pair_approxP_osc hψ hχ N k a hh0.ne', ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
  calc
    _ ≤ h * (C₁ * h ^ N * modalHk R (modalZ k R)) :=
      mul_le_mul_of_nonneg_left hb hh0.le
    _ ≤ h * (C₁ * h ^ N * C₂) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hH (by positivity)) hh0.le
    _ = _ := by rw [pow_succ]; ring

private lemma pair_add_left {f g u : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    radPair (fun r => f r + g r) u = radPair f u + radPair g u := by
  unfold radPair
  rw [← integral_add (pair_integrable hf hu) (pair_integrable hg hu)]
  apply integral_congr_ae
  filter_upwards with r
  ring

private lemma pair_const_left (c : ℂ) (f u : ℝ → ℂ) :
    radPair (fun r => c * f r) u = c * radPair f u := by
  unfold radPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  ring

private lemma coeffA_zero_norm_le (k a r : ℝ) (ψ : ℝ → ℂ)
    (ha : 0 ≤ a) : ‖coeffA k ψ 0 a r‖ ≤ ‖ψ r‖ := by
  have he : Real.exp (-(a ^ 3 * radBaseB' k r ^ 2 / 3)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ a ^ 3 * radBaseB' k r ^ 2 / 3 := by positivity
      linarith)
  rw [coeffA, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) he

private lemma uniform_pair_bound {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) :
    ∃ C > 0, ∀ k ∈ K, ∀ a ≥ 0, ‖radPair (f k) (coeffA k ψ 0 a)‖ ≤ C := by
  let G : ℝ × ℝ → ℝ := fun p => ‖f p.1 p.2‖ * ‖ψ p.2‖ * |p.2|
  have hG : Continuous G := by
    have hψc := hψ.1.continuous
    change Continuous (fun p : ℝ × ℝ =>
      ‖Function.uncurry f p‖ * ‖ψ p.2‖ * |p.2|)
    fun_prop
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hG.continuousOn
  let C := max M 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro k hk a ha
  let g : ℝ → ℂ := fun r => f k r * coeffA k ψ 0 a r * (r : ℂ)
  have hfc : Continuous (f k) :=
    hf.comp (show Continuous (fun r : ℝ => (k, r)) by fun_prop)
  have hgi : IntegrableOn g (Set.Ioo (0 : ℝ) 1) :=
    pair_integrable hfc (coeffA_core hψ k 0 a).1.continuous
  have hCint : IntegrableOn (fun _ : ℝ => C) (Set.Ioo (0 : ℝ) 1) :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖g r‖ ≤ C := by
    intro r hr
    have hw := hM (k, r) ⟨hk, hr.1.le, hr.2.le⟩
    have hw' : G (k, r) ≤ C :=
      (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact hw.trans (le_max_left _ _))
    dsimp [g]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (coeffA_zero_norm_le k a r ψ ha) (norm_nonneg _))
        (abs_nonneg _)).trans hw'
  change ‖∫ r in Set.Ioo (0 : ℝ) 1, g r‖ ≤ C
  calc
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) 1, ‖g r‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, C := by
      apply integral_mono_ae hgi.norm hCint
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hbound r hr
    _ = C := by
      rw [setIntegral_const]
      simp [Measure.real, Real.volume_Ioo]

private lemma radFk_joint_continuous {χ : ℝ → ℂ} (hχ : IsRadialCore χ) :
    Continuous (fun p : ℝ × ℝ => radFk p.1 χ p.2) := by
  have hd : ContDiff ℝ ∞ (deriv χ) := smooth_deriv hχ.1
  have hc := hχ.1.continuous
  have hdc := hd.continuous
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2 = 0
  · have h0 : p.2 ∉ tsupport χ := by
      rw [hp]
      exact fun hm => lt_irrefl _ (hχ.2.2 hm).1
    have hz : ∀ y, y ∉ tsupport χ → χ y = 0 := fun _ hy => core_zero_off hy
    have he : (fun q : ℝ × ℝ => radFk q.1 χ q.2) =ᶠ[𝓝 p] fun _ => (0 : ℂ) := by
      filter_upwards [continuous_snd.continuousAt
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds h0)] with q hq
      simp [radFk, hz q.2 hq, deriv_zero_off hz hq]
    rw [ContinuousAt, he.eq_of_nhds]
    exact tendsto_const_nhds.congr' he.symm
  · unfold radFk radBaseB' radBaseB''
    fun_prop (disch := assumption)

private lemma radDk_joint_continuous {χ : ℝ → ℂ} (hχ : IsRadialCore χ) :
    Continuous (fun p : ℝ × ℝ => radDk p.1 χ p.2) := by
  have hd : ContDiff ℝ ∞ (deriv χ) := smooth_deriv hχ.1
  have hdd : ContDiff ℝ ∞ (deriv (deriv χ)) := smooth_deriv hd
  have hc := hχ.1.continuous
  have hdc := hd.continuous
  have hddc := hdd.continuous
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2 = 0
  · have h0 : p.2 ∉ tsupport χ := by
      rw [hp]
      exact fun hm => lt_irrefl _ (hχ.2.2 hm).1
    have hz : ∀ y, y ∉ tsupport χ → χ y = 0 := fun _ hy => core_zero_off hy
    have hz' : ∀ y, y ∉ tsupport χ → deriv χ y = 0 :=
      fun _ hy => deriv_zero_off hz hy
    have he : (fun q : ℝ × ℝ => radDk q.1 χ q.2) =ᶠ[𝓝 p] fun _ => (0 : ℂ) := by
      filter_upwards [continuous_snd.continuousAt
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds h0)] with q hq
      simp [radDk, hz q.2 hq, hz' q.2 hq, deriv_zero_off hz' hq]
    rw [ContinuousAt, he.eq_of_nhds]
    exact tendsto_const_nhds.congr' he.symm
  · unfold radDk
    fun_prop (disch := assumption)

private def leadingPair (k a : ℝ) (ψ χ : ℝ → ℂ) : ℂ :=
  (-(a ^ 2 : ℂ)) * ∫ r in Set.Ioo (0 : ℝ) 1,
    (((radBaseB' k r ^ 2 * expFactor k a r : ℝ) : ℂ) * χ r * ψ r * (r : ℂ))

private lemma oscAmplitude_pair_split {ψ χ : ℝ → ℂ}
    (hψ : IsRadialCore ψ) (hχ : IsRadialCore χ) (k a h : ℝ) :
    radPair (oscAmplitude k a h χ) (coeffA k ψ 0 a) =
      leadingPair k a ψ χ +
        Complex.I * (a : ℂ) * (h : ℂ) * radPair (radFk k χ) (coeffA k ψ 0 a) +
        (h : ℂ) ^ 2 * radPair (radDk k χ) (coeffA k ψ 0 a) := by
  let f : ℝ → ℂ := fun r => (-(a ^ 2 : ℂ)) * ((radBaseB' k r ^ 2 : ℝ) : ℂ) * χ r
  let g : ℝ → ℂ := fun r => Complex.I * (a : ℂ) * (h : ℂ) * radFk k χ r
  let d : ℝ → ℂ := fun r => (h : ℂ) ^ 2 * radDk k χ r
  let u := coeffA k ψ 0 a
  have hf : Continuous f := by
    have hc := hχ.1.continuous
    unfold f radBaseB'
    fun_prop
  have hg : Continuous g := continuous_const.mul (radFk_continuous_core hχ k)
  have hd : Continuous d := continuous_const.mul (radDk_continuous_core hχ k)
  have hu : Continuous u := (coeffA_core hψ k 0 a).1.continuous
  have hlead : radPair f u = leadingPair k a ψ χ := by
    unfold radPair leadingPair
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    dsimp [f, u]
    rw [coeffA]
    unfold expFactor
    push_cast
    ring
  have hfg : Continuous (fun r => f r + g r) := hf.add hg
  change radPair (fun r => (f r + g r) + d r) u = _
  rw [pair_add_left hfg hd hu, pair_add_left hf hg hu, hlead]
  unfold g d
  rw [pair_const_left (Complex.I * (a : ℂ) * (h : ℂ)) (radFk k χ) u,
    pair_const_left ((h : ℂ) ^ 2) (radDk k χ) u]

private lemma first_order_remainder {ψ χ : ℝ → ℂ}
    (hψ : IsRadialCore ψ) (hχ : IsRadialCore χ)
    {K : Set ℝ} (hK : IsCompact K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) :
    ∃ C > 0, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      ‖radPair (oscAmplitude k a h χ) (coeffA k ψ 0 a) -
        leadingPair k a ψ χ‖ ≤ C * h := by
  obtain ⟨C₁, hC₁, hF⟩ := uniform_pair_bound hψ hK
    (f := fun k => radFk k χ) (radFk_joint_continuous hχ)
  obtain ⟨C₂, hC₂, hD⟩ := uniform_pair_bound hψ hK
    (f := fun k => radDk k χ) (radDk_joint_continuous hχ)
  have ha₁ := ha₀.trans_le ha
  refine ⟨a₁ * C₁ + C₂, by positivity, ?_⟩
  intro k hk a hA h hh
  have ha0 := ha₀.trans_le hA.1
  have hh0 := hh.1
  let U := radPair (radFk k χ) (coeffA k ψ 0 a)
  let V := radPair (radDk k χ) (coeffA k ψ 0 a)
  have hU : ‖U‖ ≤ C₁ := hF k hk a ha0.le
  have hV : ‖V‖ ≤ C₂ := hD k hk a ha0.le
  rw [oscAmplitude_pair_split hψ hχ]
  change ‖leadingPair k a ψ χ + Complex.I * (a : ℂ) * (h : ℂ) * U +
    (h : ℂ) ^ 2 * V - leadingPair k a ψ χ‖ ≤ _
  rw [show leadingPair k a ψ χ + Complex.I * (a : ℂ) * (h : ℂ) * U +
      (h : ℂ) ^ 2 * V - leadingPair k a ψ χ =
      Complex.I * (a : ℂ) * (h : ℂ) * U + (h : ℂ) ^ 2 * V by ring]
  calc
    _ ≤ ‖Complex.I * (a : ℂ) * (h : ℂ) * U‖ + ‖(h : ℂ) ^ 2 * V‖ :=
      norm_add_le _ _
    _ = a * h * ‖U‖ + h ^ 2 * ‖V‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ha0, abs_of_pos hh0, one_mul]
    _ ≤ a₁ * h * C₁ + h * C₂ := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_right hA.2 hh0.le)
          hU (norm_nonneg _) (by positivity)
      · exact mul_le_mul (by nlinarith [hh.2] : h ^ 2 ≤ h)
          hV (norm_nonneg _) hh0.le
    _ = _ := by ring

/-- Proof of **Theorem 1.1, equation `(1.6)`** (first-order observation pairing). -/
theorem theorem_1_1_first_order_proof (F : ModalLinearFlow)
    {ψ χ : ℝ → ℂ} (hψ : IsRadialCore ψ) (hχ : IsRadialCore χ)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0 : ℝ) ∉ K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) :
    ∃ C > 0, ∃ ν₀ > 0,
      ∀ ν ∈ Set.Ioo (0 : ℝ) ν₀, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁,
        let h := ν ^ (1 / 3 : ℝ)
        let R₀ := oscDataR k a h χ
        ‖(h : ℂ) * radPair (F.solR ν k R₀ (a / h)) (radDk k ψ) -
          (-(a ^ 2 : ℂ)) * ∫ r in Set.Ioo (0 : ℝ) 1,
            (((radBaseB' k r ^ 2 * expFactor k a r : ℝ) : ℂ) * χ r * ψ r * (r : ℂ))‖ ≤
          C * h := by
  obtain ⟨C₁, hC₁, ν₁, hν₁, hexp⟩ :=
    theorem_1_1_expansion_proof F 0 hψ hχ hK hK0 ha₀ ha
  obtain ⟨C₂, hC₂, hrem⟩ := first_order_remainder hψ hχ hK ha₀ ha
  refine ⟨C₁ + C₂, by positivity, min ν₁ 1, lt_min hν₁ zero_lt_one, ?_⟩
  intro ν hν k hk a hA
  let h := ν ^ (1 / 3 : ℝ)
  let R := oscDataR k a h χ
  let J := (h : ℂ) * radPair (F.solR ν k R (a / h)) (radDk k ψ)
  let Q := radPair (oscAmplitude k a h χ) (coeffA k ψ 0 a)
  have hh0 : 0 < h := cubeRoot_pos hν.1
  have hh1 : h ≤ 1 := cubeRoot_le_one hν.1 (hν.2.le.trans (min_le_right _ _))
  have hj : ‖J - Q‖ ≤ C₁ * h := by
    have hw := hexp ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩ k hk a hA
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one] at hw
    exact hw
  have hq : ‖Q - leadingPair k a ψ χ‖ ≤ C₂ * h :=
    hrem k hk a hA h ⟨hh0, hh1⟩
  change ‖J - leadingPair k a ψ χ‖ ≤ (C₁ + C₂) * h
  calc
    _ ≤ ‖J - Q‖ + ‖Q - leadingPair k a ψ χ‖ := by
      simpa only [dist_eq_norm] using dist_triangle J Q (leadingPair k a ψ χ)
    _ ≤ C₁ * h + C₂ * h := add_le_add hj hq
    _ = _ := by ring

end PipeRadialGrowth
