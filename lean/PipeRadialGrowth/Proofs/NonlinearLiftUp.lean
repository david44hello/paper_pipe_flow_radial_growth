-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipeRadialGrowth.Defs.Core
public import PipeRadialGrowth.Proofs.DiskPoincare
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4: Nonlinear lift-up at zero axial frequency (Proposition 4.1)

Proves:
- Energy + disk Poincaré exponential decay bounds for any axially independent strong solution.
- `proposition_4_1_small_data_proof`: `‖u(0)‖_{L²} = o(ν) ⟹ sup_{t ≥ 0} ‖u(t)‖_{L²} = o(1)`.
- Concrete nonradial compactly supported stream function `η` and divergence-free `b₀ = ∇⊥ η`
  with `2 x · b₀ ≠ 0` in `L²(𝔻)`.
- Small-time slope `w(τ) / τ → 2 x · b₀` in `L²(𝔻)` as `τ ↓ 0` via FTC and uniform continuity.
- Exact nonlinear rescaling `(u, p) = ((ν b(ν t), w(ν t)), ν² π(ν t))` and `H^m` norm `C_m ν`.
- `proposition_4_1_excursion_decay_proof`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PipeRadialGrowth

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## Helper lemmas on `Space2` / `Space3` norms and Cauchy--Schwarz on `𝔻` -/

/-- Continuous linear map extracting the transverse 2D velocity `transVec`. -/
def transVecCLM : Space3 →L[ℝ] Space2 :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

lemma transVecCLM_apply (v : Space3) : transVecCLM v = transVec v := by
  ext i; fin_cases i <;> simp [transVecCLM, transVec]

/-- Continuous linear map embedding transverse 2D velocity `b ↦ (b₁, b₂, 0)`. -/
def mkSpace3TransCLM : Space2 →L[ℝ] Space3 :=
  ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) +
  ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))

lemma mkSpace3TransCLM_apply (b : Space2) : mkSpace3TransCLM b = mkSpace3 b 0 := by
  ext i; fin_cases i <;> simp [mkSpace3TransCLM, mkSpace3]

/-- Continuous linear map embedding axial velocity `w ↦ (0, 0, w)`. -/
def mkSpace3AxCLM : ℝ →L[ℝ] Space3 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

lemma mkSpace3AxCLM_apply (s : ℝ) : mkSpace3AxCLM s = mkSpace3 0 s := by
  ext i; fin_cases i <;> simp [mkSpace3AxCLM, mkSpace3]

lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

lemma norm_sq_space3_eq (v : Space3) : ‖v‖ ^ 2 = ‖transVec v‖ ^ 2 + ‖v 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [transVec, add_assoc]

lemma norm_sq_mkSpace3 (b : Space2) (w : ℝ) : ‖mkSpace3 b w‖ ^ 2 = ‖b‖ ^ 2 + w ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [mkSpace3, Real.norm_eq_abs, sq_abs, add_assoc]

lemma transVec_mkSpace3 (b : Space2) (w : ℝ) : transVec (mkSpace3 b w) = b := by
  ext i; fin_cases i <;> rfl

lemma mkSpace3_apply_two (b : Space2) (w : ℝ) : mkSpace3 b w 2 = w := rfl

lemma normL2DiskSq_nonneg {E : Type*} [NormedAddCommGroup E] (f : Space2 → E) :
    0 ≤ normL2DiskSq f :=
  setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => sq_nonneg _

/-- Cauchy--Schwarz on `Disk`: `∫_𝔻 (x · b(x)) w(x) dx ≤ ‖b‖_{L²(𝔻)} ‖w‖_{L²(𝔻)}` for continuous
`b, w` on `ClosedDisk`. -/
lemma disk_source_le {b : Space2 → Space2} {w : Space2 → ℝ}
    (hb : ContinuousOn b ClosedDisk) (hw : ContinuousOn w ClosedDisk) :
    (∫ x in Disk, inner ℝ x (b x) * w x) ≤ normL2Disk b * normL2Disk w := by
  have hint_b : IntegrableOn (fun x => ‖b x‖ ^ 2) Disk :=
    (hb.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
  have hint_w : IntegrableOn (fun x => ‖w x‖ ^ 2) Disk :=
    (hw.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
  have hint_prod : IntegrableOn (fun x => ‖b x‖ * ‖w x‖) Disk :=
    (hb.norm.mul hw.norm).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
  have hint_src : IntegrableOn (fun x => inner ℝ x (b x) * w x) Disk :=
    ((continuousOn_id.inner hb).mul hw).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
  set A : ℝ := normL2DiskSq b
  set B : ℝ := normL2DiskSq w
  set C : ℝ := ∫ x in Disk, ‖b x‖ * ‖w x‖
  have hsrc_le : (∫ x in Disk, inner ℝ x (b x) * w x) ≤ C := by
    refine setIntegral_mono_on hint_src hint_prod disk_isOpen.measurableSet fun x hx => ?_
    have hnx : ‖x‖ ≤ 1 := le_of_lt ((mem_disk_iff_norm_lt_one x).mp hx)
    calc inner ℝ x (b x) * w x ≤ |inner ℝ x (b x) * w x| := le_abs_self _
      _ = |inner ℝ x (b x)| * ‖w x‖ := by rw [abs_mul, Real.norm_eq_abs]
      _ ≤ (‖x‖ * ‖b x‖) * ‖w x‖ := by
          gcongr; exact abs_real_inner_le_norm x (b x)
      _ ≤ (1 * ‖b x‖) * ‖w x‖ := by gcongr
      _ = ‖b x‖ * ‖w x‖ := by ring
  have hC_nn : 0 ≤ C := setIntegral_nonneg disk_isOpen.measurableSet fun x _ => by positivity
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := by
    intro t
    have h12 : IntegrableOn (fun x => t ^ 2 * ‖b x‖ ^ 2 + 2 * t * (‖b x‖ * ‖w x‖)) Disk :=
      (hint_b.const_mul (t ^ 2)).add (hint_prod.const_mul (2 * t))
    have heq : t ^ 2 * A + 2 * t * C + B =
        ∫ x in Disk, (t * ‖b x‖ + ‖w x‖) ^ 2 := by
      dsimp only [A, B, C, normL2DiskSq]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint_b.const_mul _) (hint_prod.const_mul _),
        ← integral_add h12 hint_w]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by ring
    rw [heq]
    exact setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => sq_nonneg _
  have hCS : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have h := hquad (-(B + 1) / (2 * C))
        rw [hA, mul_zero, zero_add] at h
        have : 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by field_simp [hne]; ring
        linarith
      rw [hC0, hA]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne (normL2DiskSq_nonneg b) (Ne.symm hA)
      have h := hquad (-C / A)
      have : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hA]; ring
      rw [this, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hCle : C ≤ normL2Disk b * normL2Disk w := by
    unfold normL2Disk
    rw [← Real.sqrt_mul (normL2DiskSq_nonneg b)]
    exact (Real.le_sqrt hC_nn (mul_nonneg (normL2DiskSq_nonneg b) (normL2DiskSq_nonneg w))).mpr hCS
  exact hsrc_le.trans hCle

/-! ## Section 4a: Energy + disk Poincaré exponential decay bounds -/

/-- Transverse and axial exponential decay bounds for any strong axially independent solution. -/
theorem strong_axindep_decay_bounds {L ν : ℝ} (_hL : 0 < L) (hν : 0 < ν)
    {u : ℝ → Space2 → Space3} {p : ℝ → Space2 → ℝ}
    (hsol : IsGlobalStrongAxIndepPertNS L ν u p) :
    (∀ t ≥ 0,
      normL2Disk (fun x => transVec (u t x)) ≤
        Real.exp (-(ν * lambda1Disk * t)) * normL2Disk (fun x => transVec (u 0 x))) ∧
    (∀ t ≥ 0,
      normL2Disk (fun x => u t x 2) ≤
        Real.exp (-(ν * lambda1Disk * t)) *
          (normL2Disk (fun x => u 0 x 2) + 2 * t * normL2Disk (fun x => transVec (u 0 x)))) := by
  set lam1 : ℝ := lambda1Disk
  have hlam1 : 0 < lam1 := lambda1Disk_pos
  -- Step 1: transverse decay
  have htrans : ∀ t ≥ 0,
      normL2Disk (fun x => transVec (u t x)) ≤
        Real.exp (-(ν * lam1 * t)) * normL2Disk (fun x => transVec (u 0 x)) := by
    let F : ℝ → ℝ := fun t => Real.exp (2 * ν * lam1 * t) * normL2DiskSq (fun x => transVec (u t x))
    have hF_cont : ContinuousOn F (Set.Ici (0 : ℝ)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hsol.trans_energy_cont
    have hF_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivAt F (Real.exp (2 * ν * lam1 * t) *
          (2 * ν * lam1 * normL2DiskSq (fun x => transVec (u t x)) -
            2 * ν * normGradL2DiskSq (fun x => transVec (u t x)))) t := by
      intro t ht
      rw [interior_Ici] at ht
      have h1 : HasDerivAt (fun s => Real.exp (2 * ν * lam1 * s))
          (Real.exp (2 * ν * lam1 * t) * (2 * ν * lam1)) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * ν * lam1)).exp
      have h2 := hsol.trans_energy t ht
      convert h1.mul h2 using 1
      ring
    have hF_anti : AntitoneOn F (Set.Ici (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hF_cont
        (fun t ht => (hF_deriv t ht).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hF_deriv t ht).deriv]
      rw [interior_Ici] at ht
      have hu_sm : ContDiffOn ℝ ∞ (fun x => transVec (u t x)) ClosedDisk :=
        (transVecCLM.contDiff.comp_contDiffOn (hsol.smooth_space t ht)).congr fun x _ => (transVecCLM_apply _).symm
      have hu_hw : ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → transVec (u t x) = 0 := fun x hx => by
        rw [hsol.no_slip t ht x hx]; ext i; fin_cases i <;> rfl
      have hpoinc := disk_poincare_vec hu_sm hu_hw
      have hexp_pos : 0 < Real.exp (2 * ν * lam1 * t) := Real.exp_pos _
      have hbr : 2 * ν * lam1 * normL2DiskSq (fun x => transVec (u t x)) -
          2 * ν * normGradL2DiskSq (fun x => transVec (u t x)) ≤ 0 := by
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hexp_pos) hbr
    intro t ht
    have hle : F t ≤ F 0 := hF_anti Set.self_mem_Ici ht ht
    dsimp only [F] at hle
    simp only [mul_zero, Real.exp_zero, one_mul] at hle
    have hsq : normL2DiskSq (fun x => transVec (u t x)) ≤
        Real.exp (-(2 * ν * lam1 * t)) * normL2DiskSq (fun x => transVec (u 0 x)) := by
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-(2 * ν * lam1 * t))))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    unfold normL2Disk
    calc Real.sqrt (normL2DiskSq (fun x => transVec (u t x)))
        ≤ Real.sqrt (Real.exp (-(2 * ν * lam1 * t)) * normL2DiskSq (fun x => transVec (u 0 x))) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (Real.exp (-(ν * lam1 * t)) ^ 2 * normL2DiskSq (fun x => transVec (u 0 x))) := by
          rw [← Real.exp_natCast_mul]
          congr 2; push_cast; ring_nf
      _ = Real.exp (-(ν * lam1 * t)) * Real.sqrt (normL2DiskSq (fun x => transVec (u 0 x))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  -- Step 2: axial bound via ε-regularized square root
  have haxial : ∀ t ≥ 0,
      normL2Disk (fun x => u t x 2) ≤
        Real.exp (-(ν * lam1 * t)) *
          (normL2Disk (fun x => u 0 x 2) + 2 * t * normL2Disk (fun x => transVec (u 0 x))) := by
    intro t ht
    set B0 : ℝ := normL2Disk (fun x => transVec (u 0 x))
    have hreg : ∀ ε : ℝ, 0 < ε →
        Real.exp (ν * lam1 * t) * Real.sqrt (normL2DiskSq (fun x => u t x 2) + ε ^ 2) -
          ε * Real.exp (ν * lam1 * t) - 2 * t * B0 ≤
        Real.sqrt (normL2DiskSq (fun x => u 0 x 2) + ε ^ 2) - ε := by
      intro ε hε
      let G : ℝ → ℝ := fun s =>
        Real.exp (ν * lam1 * s) * Real.sqrt (normL2DiskSq (fun x => u s x 2) + ε ^ 2) -
          ε * Real.exp (ν * lam1 * s) - 2 * s * B0
      have hG_cont : ContinuousOn G (Set.Ici (0 : ℝ)) := by
        have h1 : ContinuousOn (fun s => Real.exp (ν * lam1 * s)) (Set.Ici (0 : ℝ)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        have h2 : ContinuousOn (fun s => Real.sqrt (normL2DiskSq (fun x => u s x 2) + ε ^ 2)) (Set.Ici (0 : ℝ)) :=
          Real.continuous_sqrt.comp_continuousOn (hsol.axial_energy_cont.add continuousOn_const)
        exact ((h1.mul h2).sub (continuousOn_const.mul h1)).sub
          ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
      have hG_deriv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
          HasDerivAt G
            (Real.exp (ν * lam1 * s) *
              (ν * lam1 * Real.sqrt (normL2DiskSq (fun x => u s x 2) + ε ^ 2) +
                (-2 * ν * normGradL2DiskSq (fun x => u s x 2) +
                  4 * ∫ x in Disk, inner ℝ x (transVec (u s x)) * u s x 2) /
                (2 * Real.sqrt (normL2DiskSq (fun x => u s x 2) + ε ^ 2))) -
              ε * (Real.exp (ν * lam1 * s) * (ν * lam1)) - 2 * B0) s := by
        intro s hs
        rw [interior_Ici] at hs
        have hE_pos : 0 < normL2DiskSq (fun x => u s x 2) + ε ^ 2 :=
          add_pos_of_nonneg_of_pos (normL2DiskSq_nonneg _) (sq_pos_of_pos hε)
        have h1 : HasDerivAt (fun τ => Real.exp (ν * lam1 * τ))
            (Real.exp (ν * lam1 * s) * (ν * lam1)) s := by
          simpa using ((hasDerivAt_id s).const_mul (ν * lam1)).exp
        have h2 : HasDerivAt (fun τ => Real.sqrt (normL2DiskSq (fun x => u τ x 2) + ε ^ 2))
            ((-2 * ν * normGradL2DiskSq (fun x => u s x 2) +
                4 * ∫ x in Disk, inner ℝ x (transVec (u s x)) * u s x 2) /
              (2 * Real.sqrt (normL2DiskSq (fun x => u s x 2) + ε ^ 2))) s := by
          have ha := (hsol.axial_energy s hs).add_const (ε ^ 2)
          exact ha.sqrt (ne_of_gt hE_pos)
        have h3 : HasDerivAt (fun τ => 2 * τ * B0) (2 * B0) s := by
          simpa using ((hasDerivAt_id s).const_mul 2).mul_const B0
        have hall := ((h1.mul h2).sub (h1.const_mul ε)).sub h3
        convert hall using 1
        ring
      have hG_anti : AntitoneOn G (Set.Ici (0 : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hG_cont
          (fun s hs => (hG_deriv s hs).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        rw [(hG_deriv s hs).deriv]
        rw [interior_Ici] at hs
        set E : ℝ := normL2DiskSq (fun x => u s x 2)
        set Dg : ℝ := normGradL2DiskSq (fun x => u s x 2)
        set I : ℝ := ∫ x in Disk, inner ℝ x (transVec (u s x)) * u s x 2
        set R : ℝ := Real.sqrt (E + ε ^ 2)
        have hE_nn : 0 ≤ E := normL2DiskSq_nonneg _
        have hR_pos : 0 < R := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hE_nn (sq_pos_of_pos hε))
        have hR_sq : R ^ 2 = E + ε ^ 2 := Real.sq_sqrt (by positivity)
        have hε_le_R : ε ≤ R := by
          have : ε ^ 2 ≤ R ^ 2 := by rw [hR_sq]; linarith
          nlinarith [hε, hR_pos]
        have hu2_sm : ContDiffOn ℝ ∞ (fun x => u s x 2) ClosedDisk :=
          (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
            (hsol.smooth_space s hs)
        have hu2_hw : ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → u s x 2 = 0 := fun x hx => by
          rw [hsol.no_slip s hs x hx]; rfl
        have hpoinc : lam1 * E ≤ Dg := disk_poincare_scalar hu2_sm hu2_hw
        have hu_perp_cont : ContinuousOn (fun x => transVec (u s x)) ClosedDisk :=
          (transVecCLM.continuous.comp_continuousOn (hsol.smooth_space s hs).continuousOn).congr fun x _ => (transVecCLM_apply _).symm
        have hI_le : I ≤ Real.exp (-(ν * lam1 * s)) * B0 * R := by
          have hcs := disk_source_le hu_perp_cont hu2_sm.continuousOn
          have htr := htrans s (le_of_lt hs)
          have hsqrt_le : normL2Disk (fun x => u s x 2) ≤ R :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
          calc I ≤ normL2Disk (fun x => transVec (u s x)) * normL2Disk (fun x => u s x 2) := hcs
            _ ≤ (Real.exp (-(ν * lam1 * s)) * B0) * R := by
                have hnn2 : 0 ≤ Real.exp (-(ν * lam1 * s)) * B0 :=
                  mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.sqrt_nonneg _)
                exact mul_le_mul htr hsqrt_le (Real.sqrt_nonneg _) hnn2
        have hnum : (-2 * ν * Dg + 4 * I) / (2 * R) ≤
            -(ν * lam1 * E / R) + 2 * Real.exp (-(ν * lam1 * s)) * B0 := by
          have h2R : 0 < 2 * R := by positivity
          rw [div_le_iff₀ h2R]
          have h1 : (-(ν * lam1 * E / R) + 2 * Real.exp (-(ν * lam1 * s)) * B0) * (2 * R) =
              -2 * ν * (lam1 * E) + 4 * (Real.exp (-(ν * lam1 * s)) * B0 * R) := by
            field_simp [ne_of_gt hR_pos]; ring
          rw [h1]
          nlinarith
        have hrem : ν * lam1 * R - ν * lam1 * E / R ≤ ν * lam1 * ε := by
          have h1 : ν * lam1 * R - ν * lam1 * E / R = ν * lam1 * (ε ^ 2 / R) := by
            field_simp [ne_of_gt hR_pos]
            nlinarith [hR_sq]
          rw [h1]
          have h2 : ε ^ 2 / R ≤ ε := by
            rw [div_le_iff₀ hR_pos]
            nlinarith [hε, hε_le_R]
          have hνl : 0 < ν * lam1 := mul_pos hν hlam1
          nlinarith
        have hexp_pos : 0 < Real.exp (ν * lam1 * s) := Real.exp_pos _
        have hcancel : Real.exp (ν * lam1 * s) * (2 * Real.exp (-(ν * lam1 * s)) * B0) = 2 * B0 := by
          have : Real.exp (ν * lam1 * s) * Real.exp (-(ν * lam1 * s)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linear_combination 2 * B0 * this
        have hcomb : ν * lam1 * R + (-2 * ν * Dg + 4 * I) / (2 * R) ≤
            ν * lam1 * ε + 2 * Real.exp (-(ν * lam1 * s)) * B0 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hexp_pos)
        linarith
      have hle := hG_anti Set.self_mem_Ici ht ht
      dsimp only [G] at hle
      simpa only [mul_zero, Real.exp_zero, one_mul, mul_one, zero_mul, sub_zero] using hle
    have hlim_lhs : Tendsto
        (fun ε : ℝ => Real.exp (ν * lam1 * t) * Real.sqrt (normL2DiskSq (fun x => u t x 2) + ε ^ 2) -
          ε * Real.exp (ν * lam1 * t) - 2 * t * B0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (Real.exp (ν * lam1 * t) * normL2Disk (fun x => u t x 2) - 2 * t * B0)) := by
      have hcont : Continuous (fun ε : ℝ =>
          Real.exp (ν * lam1 * t) * Real.sqrt (normL2DiskSq (fun x => u t x 2) + ε ^ 2) -
            ε * Real.exp (ν * lam1 * t) - 2 * t * B0) := by fun_prop
      simpa [normL2Disk] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_rhs : Tendsto
        (fun ε : ℝ => Real.sqrt (normL2DiskSq (fun x => u 0 x 2) + ε ^ 2) - ε)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (normL2Disk (fun x => u 0 x 2))) := by
      have hcont : Continuous (fun ε : ℝ =>
          Real.sqrt (normL2DiskSq (fun x => u 0 x 2) + ε ^ 2) - ε) := by fun_prop
      simpa [normL2Disk] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hle0 : Real.exp (ν * lam1 * t) * normL2Disk (fun x => u t x 2) - 2 * t * B0 ≤
        normL2Disk (fun x => u 0 x 2) :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (eventually_nhdsWithin_of_forall fun ε hε => hreg ε hε)
    have hle1 : Real.exp (ν * lam1 * t) * normL2Disk (fun x => u t x 2) ≤
        normL2Disk (fun x => u 0 x 2) + 2 * t * B0 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt (Real.exp_pos (-(ν * lam1 * t))))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  exact ⟨htrans, haxial⟩

/-- Proof of **Proposition 4.1, Part 2** (`o(ν)` initial `L²` data give `o(1)` max `L²` norm). -/
theorem proposition_4_1_small_data_proof
    {L : ℝ} (hL : 0 < L)
    (u : ℝ → ℝ → Space2 → Space3) (p : ℝ → ℝ → Space2 → ℝ)
    (hsol : ∀ ν > 0, IsGlobalStrongAxIndepPertNS L ν (u ν) (p ν))
    (hsmall : Tendsto (fun ν => normL2Pipe L (u ν 0) / ν)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) :
    Tendsto (fun ν => ⨆ t : Set.Ici (0 : ℝ), normL2Pipe L (u ν t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have hlam1 : 0 < lambda1Disk := lambda1Disk_pos
  have hxe : ∀ x : ℝ, 0 ≤ x → x * Real.exp (-x) ≤ 1 := by
    intro x hx
    have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-x)))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hbound : ∀ ν > 0,
      0 ≤ (⨆ t : Set.Ici (0 : ℝ), normL2Pipe L (u ν t)) ∧
      (⨆ t : Set.Ici (0 : ℝ), normL2Pipe L (u ν t)) ≤
        2 * normL2Pipe L (u ν 0) + (2 / lambda1Disk) * (normL2Pipe L (u ν 0) / ν) := by
    intro ν hν
    have hs := hsol ν hν
    have ⟨htrans, haxial⟩ := strong_axindep_decay_bounds hL hν hs
    have hpoint : ∀ t : Set.Ici (0 : ℝ),
        normL2Pipe L (u ν t.1) ≤
          2 * normL2Pipe L (u ν 0) + (2 / lambda1Disk) * (normL2Pipe L (u ν 0) / ν) := by
      intro ⟨t, ht⟩
      by_cases ht0 : t = 0
      · subst ht0
        have hnn1 : 0 ≤ normL2Pipe L (u ν 0) := Real.sqrt_nonneg _
        have hnn2 : 0 ≤ (2 / lambda1Disk) * (normL2Pipe L (u ν 0) / ν) := by positivity
        linarith
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have htrans_le : normL2Disk (fun x => transVec (u ν t x)) ≤
          normL2Disk (fun x => transVec (u ν 0 x)) := by
        have hexp : Real.exp (-(ν * lambda1Disk * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hν hlam1])
        calc normL2Disk (fun x => transVec (u ν t x))
            ≤ Real.exp (-(ν * lambda1Disk * t)) * normL2Disk (fun x => transVec (u ν 0 x)) := htrans t ht
          _ ≤ 1 * normL2Disk (fun x => transVec (u ν 0 x)) :=
              mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)
          _ = normL2Disk (fun x => transVec (u ν 0 x)) := one_mul _
      have haxial_le : normL2Disk (fun x => u ν t x 2) ≤
          normL2Disk (fun x => u ν 0 x 2) +
            (2 / (ν * lambda1Disk)) * normL2Disk (fun x => transVec (u ν 0 x)) := by
        have hexp : Real.exp (-(ν * lambda1Disk * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hν hlam1])
        have hte : Real.exp (-(ν * lambda1Disk * t)) * (2 * t) ≤ 2 / (ν * lambda1Disk) := by
          have hνl : 0 < ν * lambda1Disk := mul_pos hν hlam1
          have hx := hxe (ν * lambda1Disk * t) (by positivity)
          rw [le_div_iff₀ hνl]
          nlinarith
        calc normL2Disk (fun x => u ν t x 2)
            ≤ Real.exp (-(ν * lambda1Disk * t)) * normL2Disk (fun x => u ν 0 x 2) +
              (Real.exp (-(ν * lambda1Disk * t)) * (2 * t)) *
                normL2Disk (fun x => transVec (u ν 0 x)) := by
                have := haxial t ht; linarith
          _ ≤ 1 * normL2Disk (fun x => u ν 0 x 2) +
              (2 / (ν * lambda1Disk)) * normL2Disk (fun x => transVec (u ν 0 x)) :=
                add_le_add (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
                  (mul_le_mul_of_nonneg_right hte (Real.sqrt_nonneg _))
          _ = normL2Disk (fun x => u ν 0 x 2) +
              (2 / (ν * lambda1Disk)) * normL2Disk (fun x => transVec (u ν 0 x)) := by ring
      have hinit_le_perp : normL2Disk (fun x => transVec (u ν 0 x)) ≤ normL2Disk (u ν 0) := by
        unfold normL2Disk normL2DiskSq
        refine Real.sqrt_le_sqrt ?_
        have hle_pt : ∀ x ∈ Disk, ‖transVec (u ν 0 x)‖ ^ 2 ≤ ‖u ν 0 x‖ ^ 2 := fun x _ => by
          rw [norm_sq_space3_eq]; linarith [sq_nonneg ‖u ν 0 x 2‖]
        by_cases hint : IntegrableOn (fun x => ‖transVec (u ν 0 x)‖ ^ 2) Disk
        · exact setIntegral_mono_on hint hs.init_L2 disk_isOpen.measurableSet hle_pt
        · rw [integral_undef hint]; exact normL2DiskSq_nonneg _
      have hinit_le_ax : normL2Disk (fun x => u ν 0 x 2) ≤ normL2Disk (u ν 0) := by
        unfold normL2Disk normL2DiskSq
        refine Real.sqrt_le_sqrt ?_
        have hle_pt : ∀ x ∈ Disk, ‖u ν 0 x 2‖ ^ 2 ≤ ‖u ν 0 x‖ ^ 2 := fun x _ => by
          rw [norm_sq_space3_eq]; linarith [sq_nonneg ‖transVec (u ν 0 x)‖]
        by_cases hint : IntegrableOn (fun x => ‖u ν 0 x 2‖ ^ 2) Disk
        · exact setIntegral_mono_on hint hs.init_L2 disk_isOpen.measurableSet hle_pt
        · rw [integral_undef hint]; exact normL2DiskSq_nonneg _
      have ht_split : normL2Disk (u ν t) ≤
          normL2Disk (fun x => transVec (u ν t x)) + normL2Disk (fun x => u ν t x 2) := by
        have hsm := hs.smooth_space t ht_pos
        have hu2_cont : ContinuousOn (fun x => u ν t x 2) ClosedDisk :=
          (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hsm.continuousOn
        have hu_perp_cont : ContinuousOn (fun x => transVec (u ν t x)) ClosedDisk :=
          (transVecCLM.continuous.comp_continuousOn hsm.continuousOn).congr fun x _ => (transVecCLM_apply _).symm
        have hi1 : IntegrableOn (fun x => ‖transVec (u ν t x)‖ ^ 2) Disk :=
          (hu_perp_cont.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
        have hi2 : IntegrableOn (fun x => ‖u ν t x 2‖ ^ 2) Disk :=
          (hu2_cont.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
        have hsq : normL2DiskSq (u ν t) =
            normL2DiskSq (fun x => transVec (u ν t x)) + normL2DiskSq (fun x => u ν t x 2) := by
          unfold normL2DiskSq
          rw [← integral_add hi1 hi2]
          exact setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => norm_sq_space3_eq (u ν t x)
        unfold normL2Disk
        rw [hsq]
        exact sqrt_add_le_add_sqrt (normL2DiskSq_nonneg _) (normL2DiskSq_nonneg _)
      -- Combine with `normL2Pipe L f = √L * normL2Disk f`
      have hpipe_eq : ∀ f : Space2 → Space3, normL2Pipe L f = Real.sqrt L * normL2Disk f := fun f => by
        unfold normL2Pipe normL2PipeSq normL2Disk
        exact Real.sqrt_mul (le_of_lt hL) _
      rw [hpipe_eq (u ν t), hpipe_eq (u ν 0)]
      have hmul_disk : normL2Disk (u ν t) ≤
          2 * normL2Disk (u ν 0) + (2 / lambda1Disk) * (normL2Disk (u ν 0) / ν) := by
        have hdiv : 2 / (ν * lambda1Disk) * normL2Disk (u ν 0) =
            (2 / lambda1Disk) * (normL2Disk (u ν 0) / ν) := by ring
        calc normL2Disk (u ν t)
            ≤ normL2Disk (fun x => transVec (u ν t x)) + normL2Disk (fun x => u ν t x 2) := ht_split
          _ ≤ normL2Disk (fun x => transVec (u ν 0 x)) +
              (normL2Disk (fun x => u ν 0 x 2) +
                (2 / (ν * lambda1Disk)) * normL2Disk (fun x => transVec (u ν 0 x))) :=
              add_le_add htrans_le haxial_le
          _ ≤ normL2Disk (u ν 0) +
              (normL2Disk (u ν 0) + (2 / (ν * lambda1Disk)) * normL2Disk (u ν 0)) := by
              have hnn : 0 ≤ 2 / (ν * lambda1Disk) := by positivity
              nlinarith
          _ = 2 * normL2Disk (u ν 0) + (2 / lambda1Disk) * (normL2Disk (u ν 0) / ν) := by linarith
      have hsqrtL : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
      have := mul_le_mul_of_nonneg_left hmul_disk hsqrtL
      linarith [show Real.sqrt L * (2 * normL2Disk (u ν 0) + (2 / lambda1Disk) * (normL2Disk (u ν 0) / ν)) =
        2 * (Real.sqrt L * normL2Disk (u ν 0)) + (2 / lambda1Disk) * ((Real.sqrt L * normL2Disk (u ν 0)) / ν) by ring]
    constructor
    · have h0 : 0 ≤ normL2Pipe L (u ν 0) := Real.sqrt_nonneg _
      have hbdd : BddAbove (Set.range fun t : Set.Ici (0 : ℝ) => normL2Pipe L (u ν t.1)) :=
        ⟨_, by rintro _ ⟨t, rfl⟩; exact hpoint t⟩
      exact h0.trans (le_ciSup hbdd ⟨0, Set.self_mem_Ici⟩)
    · exact ciSup_le hpoint
  have hnorm0 : Tendsto (fun ν : ℝ => normL2Pipe L (u ν 0))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    have hid : Tendsto (fun ν : ℝ => ν) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hsmall.mul hid
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    exact div_mul_cancel₀ _ (ne_of_gt hν)
  have hrhs : Tendsto
      (fun ν : ℝ => 2 * normL2Pipe L (u ν 0) + (2 / lambda1Disk) * (normL2Pipe L (u ν 0) / ν))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    have h1 := hnorm0.const_mul 2
    have h2 := hsmall.const_mul (2 / lambda1Disk)
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (eventually_nhdsWithin_of_forall fun ν hν => (hbound ν hν).1)
    (eventually_nhdsWithin_of_forall fun ν hν => (hbound ν hν).2)

/-! ## Section 4b: Concrete nonradial stream function, rescaling, and Proposition 4.1 Part 1 -/

/-- Radial bump supported in `closedBall 0 (1/2) ⊂ 𝔻`, equal to `1` on `closedBall 0 (1/4)`. -/
def liftBumpStruct : ContDiffBump (0 : Space2) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Nonradial compactly supported stream function `η(x) = x₁ β(x)` on `𝔻`. -/
def liftStream (x : Space2) : ℝ := x 0 * (liftBumpStruct : Space2 → ℝ) x

/-- Divergence-free initial roll velocity `b₀ = (-∂₂ η, ∂₁ η)`. -/
def liftRollB0 (x : Space2) : Space2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i =>
    match i with
    | ⟨0, _⟩ => -partial2 1 liftStream x
    | ⟨1, _⟩ => partial2 0 liftStream x

lemma liftStream_contDiff : ContDiff ℝ ∞ liftStream :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.mul liftBumpStruct.contDiff

lemma liftStream_hasCompactSupport : HasCompactSupport liftStream :=
  liftBumpStruct.hasCompactSupport.mul_left

lemma liftStream_tsupport : tsupport liftStream ⊆ Disk := by
  refine (tsupport_mul_subset_right).trans ?_
  rw [liftBumpStruct.tsupport_eq, disk_eq_ball]
  intro x hx
  rw [Metric.mem_closedBall] at hx
  rw [Metric.mem_ball]
  have hr : liftBumpStruct.rOut = 1 / 2 := rfl
  linarith

lemma liftRollB0_contDiff : ContDiff ℝ ∞ liftRollB0 := by
  have h0 : ContDiff ℝ ∞ (fun x => -partial2 1 liftStream x) :=
    ((liftStream_contDiff.fderiv_right (by simp)).clm_apply contDiff_const).neg
  have h1 : ContDiff ℝ ∞ (fun x => partial2 0 liftStream x) :=
    (liftStream_contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have heq : liftRollB0 = fun x =>
      (-partial2 1 liftStream x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (partial2 0 liftStream x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext x i; fin_cases i <;> simp [liftRollB0]
  rw [heq]
  exact (h0.smul contDiff_const).add (h1.smul contDiff_const)

lemma liftRollB0_tsupport : tsupport liftRollB0 ⊆ Disk := by
  have hsub : Function.support liftRollB0 ⊆ tsupport liftStream := by
    intro x hx
    by_contra hnot
    have hopen : IsOpen (tsupport liftStream)ᶜ := (isClosed_tsupport liftStream).isOpen_compl
    have hev : liftStream =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hnot] with y hy
      by_contra hne
      exact hy (subset_tsupport liftStream (Function.mem_support.mpr hne))
    have h0 : liftRollB0 x = 0 := by
      ext i; fin_cases i <;> simp [liftRollB0, partial2, hev.fderiv_eq]
    exact hx h0
  exact (closure_minimal hsub (isClosed_tsupport liftStream)).trans liftStream_tsupport

lemma liftRollB0_hasCompactSupport : HasCompactSupport liftRollB0 :=
  closedDisk_isCompact.of_isClosed_subset (isClosed_tsupport liftRollB0)
    (liftRollB0_tsupport.trans disk_subset_closedDisk)

lemma liftRollB0_div_free : ∀ x ∈ Disk, div2 liftRollB0 x = 0 := by
  intro x _
  unfold div2
  have hcomp0 : (fun y => liftRollB0 y 0) = fun y => -partial2 1 liftStream y := by ext y; rfl
  have hcomp1 : (fun y => liftRollB0 y 1) = fun y => partial2 0 liftStream y := by ext y; rfl
  rw [hcomp0, hcomp1]
  have hneg : partial2 0 (fun y => -partial2 1 liftStream y) x =
      -partial2 0 (partial2 1 liftStream) x := by
    unfold partial2
    rw [show (fun y => -(fderiv ℝ liftStream y) (EuclideanSpace.single 1 1)) =
        -(fun y => (fderiv ℝ liftStream y) (EuclideanSpace.single 1 1)) from rfl, fderiv_neg]
    simp
  rw [hneg]
  have hsym := ContDiffAt.isSymmSndFDerivAt (n := 2) (liftStream_contDiff.contDiffAt (x := x) |>.of_le (by simp)) (by simp)
  have heq : partial2 0 (partial2 1 liftStream) x = partial2 1 (partial2 0 liftStream) x := by
    unfold partial2
    have h1 : fderiv ℝ (fun y => fderiv ℝ liftStream y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 0 1) =
        fderiv ℝ (fderiv ℝ liftStream) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
      have hd := ((liftStream_contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
      have hc := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).hasFDerivAt.comp x hd
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) hc.fderiv
    have h2 : fderiv ℝ (fun y => fderiv ℝ liftStream y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 1 1) =
        fderiv ℝ (fderiv ℝ liftStream) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
      have hd := ((liftStream_contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
      have hc := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).hasFDerivAt.comp x hd
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (EuclideanSpace.single 1 1)) hc.fderiv
    rw [h1, h2]
    exact hsym.eq _ _
  linarith

lemma liftRollB0_on_ball {x : Space2} (hx : x ∈ Metric.ball (0 : Space2) (1 / 4)) :
    liftRollB0 x = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have hev : liftStream =ᶠ[𝓝 x] fun y => y 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    have hmem : y ∈ Metric.closedBall (0 : Space2) liftBumpStruct.rIn := by
      rw [Metric.mem_closedBall]; exact le_of_lt (Metric.mem_ball.mp hy)
    simp [liftStream, liftBumpStruct.one_of_mem_closedBall hmem]
  have hf : fderiv ℝ liftStream x = (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) := by
    rw [hev.fderiv_eq]
    exact (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).fderiv
  ext i
  fin_cases i <;> simp [liftRollB0, partial2, hf]

lemma liftRollB0_source_pos : 0 < normL2Disk (fun x => 2 * inner ℝ x (liftRollB0 x)) := by
  unfold normL2Disk normL2DiskSq
  refine Real.sqrt_pos.mpr ?_
  have hcont : Continuous (fun x : Space2 => ‖2 * inner ℝ x (liftRollB0 x)‖ ^ 2) :=
    ((continuous_const.mul (continuous_id.inner liftRollB0_contDiff.continuous)).norm).pow 2
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem disk_isOpen.measurableSet fun _ _ => sq_nonneg _)
    (hcont.continuousOn.integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk)]
  let x₀ : Space2 := (1 / 8 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hx₀_ball : x₀ ∈ Metric.ball (0 : Space2) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right]
    simp [x₀, norm_smul]
    norm_num
  have hx₀_disk : x₀ ∈ Disk := by
    rw [disk_eq_ball, Metric.mem_ball, dist_zero_right]
    have := Metric.mem_ball.mp hx₀_ball
    rw [dist_zero_right] at this
    linarith
  have hval : 2 * inner ℝ x₀ (liftRollB0 x₀) = 1 / 4 := by
    rw [liftRollB0_on_ball hx₀_ball]
    simp [x₀, inner_smul_left]
    norm_num
  have hopen : IsOpen ((fun x : Space2 => ‖2 * inner ℝ x (liftRollB0 x)‖ ^ 2) ⁻¹' Set.Ioi 0 ∩ Disk) :=
    (isOpen_Ioi.preimage hcont).inter disk_isOpen
  have hmem : x₀ ∈ (fun x : Space2 => ‖2 * inner ℝ x (liftRollB0 x)‖ ^ 2) ⁻¹' Set.Ioi 0 ∩ Disk := by
    refine ⟨?_, hx₀_disk⟩
    change 0 < ‖2 * inner ℝ x₀ (liftRollB0 x₀)‖ ^ 2
    rw [hval]; norm_num
  have hsub : ((fun x : Space2 => ‖2 * inner ℝ x (liftRollB0 x)‖ ^ 2) ⁻¹' Set.Ioi 0 ∩ Disk) ⊆
      Function.support (fun x : Space2 => ‖2 * inner ℝ x (liftRollB0 x)‖ ^ 2) ∩ Disk :=
    fun x hx => ⟨ne_of_gt hx.1, hx.2⟩
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨x₀, hmem⟩) (measure_mono hsub)

lemma liftRollB0_Hm_pos {L : ℝ} (hL : 0 < L) (m : ℕ) :
    0 < normHmPipe L m (fun x => mkSpace3 (liftRollB0 x) 0) := by
  unfold normHmPipe normHmPipeSq
  refine Real.sqrt_pos.mpr (mul_pos hL ?_)
  have h0_mem : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
  have hnonneg : ∀ j ∈ Finset.range (m + 1),
      0 ≤ ∫ x in Disk, ‖iteratedFDeriv ℝ j (fun x => mkSpace3 (liftRollB0 x) 0) x‖ ^ 2 :=
    fun _ _ => setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => sq_nonneg _
  have hpos0 : 0 < ∫ x in Disk, ‖iteratedFDeriv ℝ 0 (fun x => mkSpace3 (liftRollB0 x) 0) x‖ ^ 2 := by
    have hcont : Continuous (fun x : Space2 => ‖mkSpace3 (liftRollB0 x) 0‖ ^ 2) := by
      simp_rw [← mkSpace3TransCLM_apply]
      exact (mkSpace3TransCLM.continuous.comp liftRollB0_contDiff.continuous).norm.pow 2
    have heq : (fun x : Space2 => ‖iteratedFDeriv ℝ 0 (fun x => mkSpace3 (liftRollB0 x) 0) x‖ ^ 2) =
        fun x => ‖mkSpace3 (liftRollB0 x) 0‖ ^ 2 := by
      ext x; rw [norm_iteratedFDeriv_zero]
    rw [heq, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem disk_isOpen.measurableSet fun _ _ => sq_nonneg _)
      (hcont.continuousOn.integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk)]
    have hopen : IsOpen ((fun x : Space2 => ‖mkSpace3 (liftRollB0 x) 0‖ ^ 2) ⁻¹' Set.Ioi 0 ∩ Disk) :=
      (isOpen_Ioi.preimage hcont).inter disk_isOpen
    have h0_mem' : (0 : Space2) ∈ (fun x : Space2 => ‖mkSpace3 (liftRollB0 x) 0‖ ^ 2) ⁻¹' Set.Ioi 0 ∩ Disk := by
      refine ⟨?_, by rw [disk_eq_ball]; exact Metric.mem_ball_self zero_lt_one⟩
      change 0 < ‖mkSpace3 (liftRollB0 0) 0‖ ^ 2
      rw [liftRollB0_on_ball (Metric.mem_ball_self (by norm_num)), norm_sq_mkSpace3]
      simp
    have hsub : ((fun x : Space2 => ‖mkSpace3 (liftRollB0 x) 0‖ ^ 2) ⁻¹' Set.Ioi 0 ∩ Disk) ⊆
        Function.support (fun x : Space2 => ‖mkSpace3 (liftRollB0 x) 0‖ ^ 2) ∩ Disk :=
      fun x hx => ⟨ne_of_gt hx.1, hx.2⟩
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨0, h0_mem'⟩) (measure_mono hsub)
  exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnonneg h0_mem)

/-- Rescaling lemma: a global rescaled 2D NS + streak solution `(b, w, π)` yields a global
strong axially independent solution `(u, p) = ((ν b(ν t), w(ν t)), ν² π(ν t))` of the exact
3D nonlinear perturbation equations. -/
lemma rescaled_isGlobalStrongAxIndepPertNS {L ν : ℝ} (_hL : 0 < L) (hν : 0 < ν)
    {b : ℝ → Space2 → Space2} {w π : ℝ → Space2 → ℝ}
    (hb_sm : ∀ τ > 0, ContDiffOn ℝ ∞ (b τ) ClosedDisk)
    (hw_sm : ∀ τ ≥ 0, ContDiffOn ℝ ∞ (w τ) ClosedDisk)
    (hb0 : ∀ x, b 0 x = liftRollB0 x)
    (hw0 : ∀ x, w 0 x = 0)
    (hdiv : ∀ τ > 0, ∀ x ∈ Disk, div2 (b τ) x = 0)
    (hnoslip : ∀ τ > 0, ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → b τ x = 0 ∧ w τ x = 0)
    (hb_eq : ∀ τ > 0, ∀ x ∈ Disk, ∀ i : Fin 2,
      deriv (fun s => b s x i) τ + advect2 (b τ) (fun y => b τ y i) x -
        lap2 (fun y => b τ y i) x + partial2 i (π τ) x = 0)
    (hw_eq : ∀ τ > 0, ∀ x ∈ Disk,
      HasDerivAt (fun s => w s x)
        (2 * inner ℝ x (b τ x) - advect2 (b τ) (w τ) x + lap2 (w τ) x) τ)
    (hb_econt : ContinuousOn (fun s => normL2DiskSq (b s)) (Set.Ici (0 : ℝ)))
    (hw_econt : ContinuousOn (fun s => normL2DiskSq (w s)) (Set.Ici (0 : ℝ)))
    (hb_en : ∀ τ > 0, HasDerivAt (fun s => normL2DiskSq (b s)) (-2 * normGradL2DiskSq (b τ)) τ)
    (hw_en : ∀ τ > 0, HasDerivAt (fun s => normL2DiskSq (w s))
      (-2 * normGradL2DiskSq (w τ) + 4 * ∫ x in Disk, inner ℝ x (b τ x) * w τ x) τ) :
    IsGlobalStrongAxIndepPertNS L ν
      (fun t x => mkSpace3 (ν • b (ν * t) x) (w (ν * t) x))
      (fun t x => ν ^ 2 * π (ν * t) x) := by
  let u : ℝ → Space2 → Space3 := fun t x => mkSpace3 (ν • b (ν * t) x) (w (ν * t) x)
  let p : ℝ → Space2 → ℝ := fun t x => ν ^ 2 * π (ν * t) x
  have hu_split : ∀ t x, u t x = mkSpace3TransCLM (ν • b (ν * t) x) + mkSpace3AxCLM (w (ν * t) x) := by
    intro t x
    rw [mkSpace3TransCLM_apply, mkSpace3AxCLM_apply]
    ext i; fin_cases i <;> simp [u, mkSpace3]
  refine
    { init_L2 := ?_
      smooth_space := ?_
      div_free := ?_
      no_slip := ?_
      trans_eq := ?_
      axial_eq := ?_
      trans_energy_cont := ?_
      axial_energy_cont := ?_
      trans_energy := ?_
      axial_energy := ?_ }
  · have hu0 : ∀ x, u 0 x = mkSpace3 (ν • liftRollB0 x) 0 := fun x => by
      simp [u, hb0 x, hw0 x]
    have hcd0 : ContDiff ℝ ∞ (fun x => mkSpace3 (ν • liftRollB0 x) 0) := by
      have h0 : ContDiff ℝ ∞ (fun x => ν * liftRollB0 x 0) :=
        contDiff_const.mul ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp liftRollB0_contDiff)
      have h1 : ContDiff ℝ ∞ (fun x => ν * liftRollB0 x 1) :=
        contDiff_const.mul ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp liftRollB0_contDiff)
      have hsum : ContDiff ℝ ∞ (fun x => (ν * liftRollB0 x 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (ν * liftRollB0 x 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) :=
        (h0.smul contDiff_const).add (h1.smul contDiff_const)
      have heq : (fun x => (ν * liftRollB0 x 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (ν * liftRollB0 x 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
          (fun x => mkSpace3 (ν • liftRollB0 x) 0) := by
        ext x i; fin_cases i <;> simp [mkSpace3]
      exact heq ▸ hsum
    have hc : Continuous (fun x => ‖u 0 x‖ ^ 2) := by
      simp_rw [hu0]
      exact (hcd0.continuous.norm).pow 2
    exact hc.continuousOn.integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
  · intro t ht
    have hνt : 0 < ν * t := mul_pos hν ht
    have hb0_cd : ContDiffOn ℝ ∞ (fun x => ν * b (ν * t) x 0) ClosedDisk :=
      contDiffOn_const.mul ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hb_sm (ν * t) hνt))
    have hb1_cd : ContDiffOn ℝ ∞ (fun x => ν * b (ν * t) x 1) ClosedDisk :=
      contDiffOn_const.mul ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hb_sm (ν * t) hνt))
    have hsum : ContDiffOn ℝ ∞
        (fun x => (ν * b (ν * t) x 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (ν * b (ν * t) x 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (w (ν * t) x) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ClosedDisk :=
      ((hb0_cd.smul contDiffOn_const).add (hb1_cd.smul contDiffOn_const)).add
        ((hw_sm (ν * t) (le_of_lt hνt)).smul contDiffOn_const)
    refine hsum.congr fun x _ => ?_
    ext i; fin_cases i <;> simp [mkSpace3]
  · intro t ht x hx
    have hνt : 0 < ν * t := mul_pos hν ht
    have htr : (fun y => transVec (mkSpace3 (ν • b (ν * t) y) (w (ν * t) y))) = fun y => ν • b (ν * t) y := by
      ext y i; fin_cases i <;> rfl
    rw [htr]
    unfold div2 partial2
    have h0 : fderiv ℝ (fun y => (ν • b (ν * t) y) 0) x =
        ν • fderiv ℝ (fun y => b (ν * t) y 0) x := by
      have hd := (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hb_sm (ν * t) hνt)).contDiffAt
        (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_subset_closedDisk)).differentiableAt (by simp)
      exact fderiv_const_mul hd ν
    have h1 : fderiv ℝ (fun y => (ν • b (ν * t) y) 1) x =
        ν • fderiv ℝ (fun y => b (ν * t) y 1) x := by
      have hd := (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hb_sm (ν * t) hνt)).contDiffAt
        (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_subset_closedDisk)).differentiableAt (by simp)
      exact fderiv_const_mul hd ν
    rw [h0, h1]
    simp
    have hd := hdiv (ν * t) hνt x hx
    unfold div2 partial2 at hd
    linear_combination ν * hd
  · intro t ht x hx
    have hνt : 0 < ν * t := mul_pos hν ht
    have hns := hnoslip (ν * t) hνt x hx
    ext i; fin_cases i <;> simp [mkSpace3, hns.1, hns.2]
  · intro t ht x hx i
    have hνt : 0 < ν * t := mul_pos hν ht
    have hbi : (fun y => (mkSpace3 (ν • b (ν * t) y) (w (ν * t) y)) i.castSucc) = fun y => ν * b (ν * t) y i := by
      ext y; fin_cases i <;> rfl
    have hbi_s : (fun s => (mkSpace3 (ν • b (ν * s) x) (w (ν * s) x)) i.castSucc) = fun s => ν * b (ν * s) x i := by
      ext s; fin_cases i <;> rfl
    have htr : (fun y => transVec (mkSpace3 (ν • b (ν * t) y) (w (ν * t) y))) = fun y => ν • b (ν * t) y := by
      ext y j; fin_cases j <;> rfl
    rw [hbi, hbi_s, htr]
    have hd_t : deriv (fun s => ν * b (ν * s) x i) t =
        ν ^ 2 * deriv (fun τ => b τ x i) (ν * t) := by
      have hcomp : deriv (fun s => b (ν * s) x i) t = ν * deriv (fun τ => b τ x i) (ν * t) := by
        simpa [mul_comm] using deriv_comp_mul_left ν (fun τ => b τ x i) t
      rw [deriv_const_mul_field, hcomp]; ring
    have hsm_bi : ContDiffOn ℝ ∞ (fun y => b (ν * t) y i) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hb_sm (ν * t) hνt)
    have hpart_smul : ∀ j : Fin 2, ∀ y ∈ Disk,
        partial2 j (fun z => ν * b (ν * t) z i) y = ν * partial2 j (fun z => b (ν * t) z i) y := by
      intro j y hy
      unfold partial2
      have hd := (hsm_bi.contDiffAt (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_subset_closedDisk)).differentiableAt (by simp)
      rw [fderiv_const_mul hd]; simp
    have hadv : advect2 (fun y => ν • b (ν * t) y) (fun y => ν * b (ν * t) y i) x =
        ν ^ 2 * advect2 (b (ν * t)) (fun y => b (ν * t) y i) x := by
      unfold advect2
      rw [hpart_smul 0 x hx, hpart_smul 1 x hx]
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have hlap : lap2 (fun y => ν * b (ν * t) y i) x = ν * lap2 (fun y => b (ν * t) y i) x := by
      unfold lap2
      have h1 (j : Fin 2) : partial2 j (partial2 j (fun y => ν * b (ν * t) y i)) x =
          ν * partial2 j (partial2 j (fun y => b (ν * t) y i)) x := by
        have hev : partial2 j (fun y => ν * b (ν * t) y i) =ᶠ[𝓝 x]
            fun y => ν * partial2 j (fun z => b (ν * t) z i) y := by
          filter_upwards [disk_isOpen.mem_nhds hx] with y hy using hpart_smul j y hy
        change (fderiv ℝ (partial2 j (fun y => ν * b (ν * t) y i)) x) (EuclideanSpace.single j 1) =
          ν * (fderiv ℝ (partial2 j (fun y => b (ν * t) y i)) x) (EuclideanSpace.single j 1)
        rw [hev.fderiv_eq]
        have hdj : DifferentiableAt ℝ (partial2 j (fun z => b (ν * t) z i)) x :=
          ((((hsm_bi.mono disk_subset_closedDisk).fderiv_of_isOpen disk_isOpen (m := ∞) (by simp)).clm_apply
            (contDiffOn_const (c := EuclideanSpace.single j (1 : ℝ)))).contDiffAt
            (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
        rw [fderiv_const_mul hdj]; simp
      rw [h1 0, h1 1]; ring
    have hp_part : partial2 i (fun y => ν ^ 2 * π (ν * t) y) x = ν ^ 2 * partial2 i (π (ν * t)) x := by
      unfold partial2
      by_cases hdp : DifferentiableAt ℝ (π (ν * t)) x
      · rw [fderiv_const_mul hdp]; simp
      · rw [fderiv_zero_of_not_differentiableAt hdp]
        have hnd : ¬ DifferentiableAt ℝ (fun y => ν ^ 2 * π (ν * t) y) x := by
          intro hd
          have := hd.const_mul (ν ^ 2)⁻¹
          have hne : ν ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hν)
          have heq : (fun y => (ν ^ 2)⁻¹ * (ν ^ 2 * π (ν * t) y)) = π (ν * t) := by
            ext y; field_simp [hne]
          rw [heq] at this; exact hdp this
        rw [fderiv_zero_of_not_differentiableAt hnd]; simp
    rw [hd_t, hadv, hlap, hp_part]
    have heq := hb_eq (ν * t) hνt x hx i
    linear_combination ν ^ 2 * heq
  · intro t ht x hx
    have hνt : 0 < ν * t := mul_pos hν ht
    have htr : (fun y => transVec (mkSpace3 (ν • b (ν * t) y) (w (ν * t) y))) = fun y => ν • b (ν * t) y := by
      ext y j; fin_cases j <;> rfl
    have hu2_t : (fun s => (mkSpace3 (ν • b (ν * s) x) (w (ν * s) x)) 2) = fun s => w (ν * s) x := by ext s; rfl
    have hu2_x : (fun y => (mkSpace3 (ν • b (ν * t) y) (w (ν * t) y)) 2) = w (ν * t) := by ext y; rfl
    rw [htr, hu2_t, hu2_x]
    have hd_t : deriv (fun s => w (ν * s) x) t =
        ν * (2 * inner ℝ x (b (ν * t) x) - advect2 (b (ν * t)) (w (ν * t)) x + lap2 (w (ν * t)) x) := by
      have hcomp := (hw_eq (ν * t) hνt x hx).comp t ((hasDerivAt_id t).const_mul ν)
      change deriv ((fun s => w s x) ∘ (fun s => ν * s)) t = _
      rw [hcomp.deriv]; ring
    have hadv : advect2 (fun y => ν • b (ν * t) y) (w (ν * t)) x =
        ν * advect2 (b (ν * t)) (w (ν * t)) x := by
      unfold advect2; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have htr_x : transVec (mkSpace3 (ν • b (ν * t) x) (w (ν * t) x)) = ν • b (ν * t) x := by
      ext j; fin_cases j <;> rfl
    have hinn : inner ℝ x (ν • b (ν * t) x) = ν * inner ℝ x (b (ν * t) x) := inner_smul_right _ _ _
    rw [hd_t, hadv, htr_x, hinn]; ring
  · have heq : (fun s => normL2DiskSq (fun y => transVec (mkSpace3 (ν • b (ν * s) y) (w (ν * s) y)))) =
        fun s => ν ^ 2 * normL2DiskSq (b (ν * s)) := by
      ext s; unfold normL2DiskSq
      rw [← integral_const_mul]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
      dsimp only
      have : transVec (mkSpace3 (ν • b (ν * s) x) (w (ν * s) x)) = ν • b (ν * s) x := by ext i; fin_cases i <;> rfl
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hν, mul_pow]
    rw [heq]
    exact continuousOn_const.mul (hb_econt.comp (continuousOn_const.mul continuousOn_id)
      fun s hs => mul_nonneg (le_of_lt hν) hs)
  · have heq : (fun s => normL2DiskSq (fun y => (mkSpace3 (ν • b (ν * s) y) (w (ν * s) y)) 2)) =
        fun s => normL2DiskSq (w (ν * s)) := by ext s; rfl
    rw [heq]
    exact hw_econt.comp (continuousOn_const.mul continuousOn_id)
      fun s hs => mul_nonneg (le_of_lt hν) hs
  · intro t ht
    have hνt : 0 < ν * t := mul_pos hν ht
    have heq : (fun s => normL2DiskSq (fun y => transVec (mkSpace3 (ν • b (ν * s) y) (w (ν * s) y)))) =
        fun s => ν ^ 2 * normL2DiskSq (b (ν * s)) := by
      ext s; unfold normL2DiskSq
      rw [← integral_const_mul]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
      dsimp only
      have : transVec (mkSpace3 (ν • b (ν * s) x) (w (ν * s) x)) = ν • b (ν * s) x := by ext i; fin_cases i <;> rfl
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hν, mul_pow]
    have hgrad : normGradL2DiskSq (fun y => transVec (mkSpace3 (ν • b (ν * t) y) (w (ν * t) y))) =
        ν ^ 2 * normGradL2DiskSq (b (ν * t)) := by
      unfold normGradL2DiskSq
      rw [← integral_const_mul]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => ?_
      have htr : (fun y => transVec (mkSpace3 (ν • b (ν * t) y) (w (ν * t) y))) = fun y => ν • b (ν * t) y := by
        ext y i; fin_cases i <;> rfl
      have hd := ((hb_sm (ν * t) hνt).contDiffAt
        (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_subset_closedDisk)).differentiableAt (by simp)
      have hp (i : Fin 2) : partial2 i (fun y => transVec (mkSpace3 (ν • b (ν * t) y) (w (ν * t) y))) x =
          ν • partial2 i (b (ν * t)) x := by
        unfold partial2
        have hsm : (fun y => ν • b (ν * t) y) = ν • b (ν * t) := rfl
        rw [htr, hsm, fderiv_const_smul hd ν]; simp
      rw [hp 0, hp 1, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hν, mul_pow, mul_pow]
      ring
    rw [heq, hgrad]
    have hcomp := ((hb_en (ν * t) hνt).comp t ((hasDerivAt_id t).const_mul ν)).const_mul (ν ^ 2)
    exact hcomp.congr_deriv (by ring)
  · intro t ht
    have hνt : 0 < ν * t := mul_pos hν ht
    have heq : (fun s => normL2DiskSq (fun y => (mkSpace3 (ν • b (ν * s) y) (w (ν * s) y)) 2)) =
        fun s => normL2DiskSq (w (ν * s)) := by ext s; rfl
    have hgrad : normGradL2DiskSq (fun y => (mkSpace3 (ν • b (ν * t) y) (w (ν * t) y)) 2) =
        normGradL2DiskSq (w (ν * t)) := rfl
    have hsrc : (∫ x in Disk, inner ℝ x (transVec (mkSpace3 (ν • b (ν * t) x) (w (ν * t) x))) *
          (mkSpace3 (ν • b (ν * t) x) (w (ν * t) x)) 2) =
        ν * ∫ x in Disk, inner ℝ x (b (ν * t) x) * w (ν * t) x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
      have : transVec (mkSpace3 (ν • b (ν * t) x) (w (ν * t) x)) = ν • b (ν * t) x := by ext i; fin_cases i <;> rfl
      rw [this, inner_smul_right]
      change ν * inner ℝ x (b (ν * t) x) * w (ν * t) x = _
      ring
    rw [heq, hgrad, hsrc]
    have hcomp := (hw_en (ν * t) hνt).comp t ((hasDerivAt_id t).const_mul ν)
    exact hcomp.congr_deriv (by ring)

/-- Proof of **Proposition 4.1, Part 1** (excursion from `C_m ν` data in every `H^m` and decay). -/
theorem proposition_4_1_excursion_decay_proof (NS : AxiallyIndependentNSSystem)
    {L : ℝ} (hL : 0 < L) :
    ∃ ρ > 0, ∃ τ₀ > 0, ∃ C : ℕ → ℝ, (∀ m : ℕ, 0 < C m) ∧
      ∀ ν > 0, ∃ (u : ℝ → Space2 → Space3) (p : ℝ → Space2 → ℝ),
        IsGlobalStrongAxIndepPertNS L ν u p ∧
        ContDiff ℝ ∞ (u 0) ∧
        (∀ x ∈ Disk, div2 (fun y => transVec (u 0 y)) x = 0) ∧
        (∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 → u 0 x = 0) ∧
        Tendsto (fun t => normL2Pipe L (fun x => u t x - u 0 x))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        (∀ m : ℕ, normHmPipe L m (u 0) = C m * ν) ∧
        normL2Pipe L (u (τ₀ / ν)) > ρ ∧
        Tendsto (fun t => normL2Pipe L (u t)) atTop (nhds 0) := by
  obtain ⟨b, w, π, hb_sm, hw_sm, hb_cont, hS_cont, hw_tcont, hb0, hw0, hdiv, hnoslip,
    hb_eq, hw_eq, hb_econt, hw_econt, hb_en, hw_en⟩ :=
    NS.solve liftRollB0 liftRollB0_contDiff liftRollB0_hasCompactSupport
      liftRollB0_tsupport liftRollB0_div_free
  -- Step 1: prove `w(τ)/τ → 2 x · b₀` in `L²(𝔻)` as `τ ↓ 0` via FTC + uniform continuity
  let S : ℝ × Space2 → ℝ := fun q =>
    2 * inner ℝ q.2 (b q.1 q.2) - advect2 (b q.1) (w q.1) q.2 + lap2 (w q.1) q.2
  have hS0 : ∀ x ∈ Disk, S (0, x) = 2 * inner ℝ x (liftRollB0 x) := by
    intro x hx
    have hw0_fn : w 0 = fun _ => (0 : ℝ) := funext hw0
    have hp0 : ∀ i : Fin 2, ∀ y ∈ Disk, partial2 i (w 0) y = 0 := fun i y _ => by
      unfold partial2; rw [hw0_fn, fderiv_const_apply]; simp
    have hlap0 : lap2 (w 0) x = 0 := by
      unfold lap2
      have h0 : partial2 0 (partial2 0 (w 0)) x = 0 := by
        have hev : partial2 0 (w 0) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [disk_isOpen.mem_nhds hx] with y hy using hp0 0 y hy
        change fderiv ℝ (partial2 0 (w 0)) x (EuclideanSpace.single 0 1) = 0
        rw [hev.fderiv_eq, fderiv_const_apply]; simp
      have h1 : partial2 1 (partial2 1 (w 0)) x = 0 := by
        have hev : partial2 1 (w 0) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [disk_isOpen.mem_nhds hx] with y hy using hp0 1 y hy
        change fderiv ℝ (partial2 1 (w 0)) x (EuclideanSpace.single 1 1) = 0
        rw [hev.fderiv_eq, fderiv_const_apply]; simp
      linarith
    have hadv0 : advect2 (b 0) (w 0) x = 0 := by
      unfold advect2; rw [hp0 0 x hx, hp0 1 x hx]; ring
    dsimp only [S]
    rw [hb0 x, hadv0, hlap0]; ring
  have hslope_lim : Tendsto
      (fun τ => normL2Disk (fun x => w τ x / τ - 2 * inner ℝ x (liftRollB0 x)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    have huc : UniformContinuousOn S (Set.Icc (0 : ℝ) 1 ×ˢ ClosedDisk) :=
      (isCompact_Icc.prod closedDisk_isCompact).uniformContinuousOn_of_continuous hS_cont
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set V : ℝ := (volume Disk).toReal
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    set ε' : ℝ := ε / (2 * Real.sqrt (V + 1))
    have hε' : 0 < ε' := by positivity
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ0, hδ0, hδ_uc⟩ := huc ε' hε'
    refine ⟨min δ0 1, lt_min hδ0 zero_lt_one, fun τ hτ_pos hτ_dist => ?_⟩
    have hτ0 : 0 < τ := hτ_pos
    have hτ1 : τ ≤ 1 := by
      have : |τ| < min δ0 1 := by simpa [Real.dist_eq] using hτ_dist
      rw [abs_of_pos hτ0] at this
      exact le_of_lt (lt_of_lt_of_le this (min_le_right _ _))
    have hτδ : τ < δ0 := by
      have : |τ| < min δ0 1 := by simpa [Real.dist_eq] using hτ_dist
      rw [abs_of_pos hτ0] at this
      exact lt_of_lt_of_le this (min_le_left _ _)
    have hpt : ∀ x ∈ Disk, ‖w τ x / τ - 2 * inner ℝ x (liftRollB0 x)‖ ≤ ε' := by
      intro x hx
      have hftc : w τ x = ∫ s in (0 : ℝ)..τ, S (s, x) := by
        have hcont_s : ContinuousOn (fun s => S (s, x)) (Set.Icc 0 τ) := by
          refine hS_cont.comp (continuousOn_id.prodMk continuousOn_const) ?_
          intro s hs
          exact ⟨⟨hs.1, le_trans hs.2 hτ1⟩, disk_subset_closedDisk hx⟩
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hτ0)
          ((hw_tcont x hx).mono (Set.Icc_subset_Icc_right hτ1))
          (fun s hs => hw_eq s hs.1 x hx) (hcont_s.intervalIntegrable_of_Icc (le_of_lt hτ0))
        rw [hw0 x, sub_zero] at h
        exact h.symm
      have hdiff : w τ x / τ - 2 * inner ℝ x (liftRollB0 x) =
          τ⁻¹ * ∫ s in (0 : ℝ)..τ, (S (s, x) - S (0, x)) := by
        rw [hftc, ← hS0 x hx]
        have hcont_s : ContinuousOn (fun s => S (s, x)) (Set.Icc 0 τ) := by
          refine hS_cont.comp (continuousOn_id.prodMk continuousOn_const) ?_
          intro s hs
          exact ⟨⟨hs.1, le_trans hs.2 hτ1⟩, disk_subset_closedDisk hx⟩
        rw [intervalIntegral.integral_sub (hcont_s.intervalIntegrable_of_Icc (le_of_lt hτ0))
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [ne_of_gt hτ0]
      rw [hdiff, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ0)]
      have hle_int : ‖∫ s in (0 : ℝ)..τ, (S (s, x) - S (0, x))‖ ≤ ε' * τ := by
        have hsub : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖S (s, x) - S (0, x)‖ ≤ ε' := by
          intro s hs
          have hmem1 : (s, x) ∈ Set.Icc (0 : ℝ) 1 ×ˢ ClosedDisk :=
            ⟨⟨hs.1, le_trans hs.2 hτ1⟩, disk_subset_closedDisk hx⟩
          have hmem2 : (0, x) ∈ Set.Icc (0 : ℝ) 1 ×ˢ ClosedDisk :=
            ⟨⟨le_rfl, zero_le_one⟩, disk_subset_closedDisk hx⟩
          have hd : dist (s, x) (0, x) < δ0 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
              abs_of_nonneg hs.1]
            exact lt_of_le_of_lt hs.2 hτδ
          exact le_of_lt (by simpa [Real.dist_eq] using hδ_uc (s, x) hmem1 (0, x) hmem2 hd)
        have hcont_diff : ContinuousOn (fun s => S (s, x) - S (0, x)) (Set.Icc 0 τ) :=
          (hS_cont.comp ((continuousOn_id (s := Set.Icc (0 : ℝ) τ)).prodMk continuousOn_const) fun s hs =>
            ⟨⟨hs.1, le_trans hs.2 hτ1⟩, disk_subset_closedDisk hx⟩).sub continuousOn_const
        calc ‖∫ s in (0 : ℝ)..τ, (S (s, x) - S (0, x))‖
            ≤ ∫ s in (0 : ℝ)..τ, ‖S (s, x) - S (0, x)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (le_of_lt hτ0)
          _ ≤ ∫ _s in (0 : ℝ)..τ, ε' :=
              intervalIntegral.integral_mono_on (le_of_lt hτ0)
                (hcont_diff.norm.intervalIntegrable_of_Icc (le_of_lt hτ0))
                intervalIntegrable_const hsub
          _ = ε' * τ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      calc τ⁻¹ * ‖∫ s in (0 : ℝ)..τ, (S (s, x) - S (0, x))‖
          ≤ τ⁻¹ * (ε' * τ) := mul_le_mul_of_nonneg_left hle_int (le_of_lt (inv_pos.mpr hτ0))
        _ = ε' := by field_simp [ne_of_gt hτ0]
    have hnn_norm : 0 ≤ normL2Disk (fun x => w τ x / τ - 2 * inner ℝ x (liftRollB0 x)) := Real.sqrt_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_norm]
    have hsq_le : normL2DiskSq (fun x => w τ x / τ - 2 * inner ℝ x (liftRollB0 x)) ≤ ε' ^ 2 * V := by
      unfold normL2DiskSq
      have hcont_d : ContinuousOn (fun x => ‖w τ x / τ - 2 * inner ℝ x (liftRollB0 x)‖ ^ 2) ClosedDisk :=
        ((((hw_sm τ (le_of_lt hτ0)).continuousOn.div_const τ).sub
          (continuous_const.mul (continuous_id.inner liftRollB0_contDiff.continuous)).continuousOn).norm).pow 2
      calc ∫ x in Disk, ‖w τ x / τ - 2 * inner ℝ x (liftRollB0 x)‖ ^ 2
          ≤ ∫ _x in Disk, ε' ^ 2 :=
            setIntegral_mono_on
              (hcont_d.integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk)
              (integrableOn_const (by rw [disk_eq_ball]; exact measure_ball_lt_top.ne))
              disk_isOpen.measurableSet (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2)
        _ = ε' ^ 2 * V := by rw [setIntegral_const, Measure.real_def, smul_eq_mul]; dsimp only [V]; ring
    calc normL2Disk (fun x => w τ x / τ - 2 * inner ℝ x (liftRollB0 x))
        ≤ Real.sqrt (ε' ^ 2 * (V + 1)) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε'])
      _ = ε' * Real.sqrt (V + 1) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hε')]
      _ = ε / 2 := by
          dsimp only [ε']
          have hs_ne : Real.sqrt (V + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
          field_simp [hs_ne]
      _ < ε := half_lt_self hε
  -- Step 2: choose `τ₀ > 0` and `ρ > 0`
  set Msrc : ℝ := normL2Disk (fun x => 2 * inner ℝ x (liftRollB0 x))
  have hMsrc : 0 < Msrc := liftRollB0_source_pos
  have hev_small : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      normL2Disk (fun x => w τ x / τ - 2 * inner ℝ x (liftRollB0 x)) < Msrc / 2 :=
    (Metric.tendsto_nhds.mp hslope_lim (Msrc / 2) (half_pos hMsrc)).mono fun τ hτ => by
      have hnn : 0 ≤ normL2Disk (fun x => w τ x / τ - 2 * inner ℝ x (liftRollB0 x)) := Real.sqrt_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hτ
      exact hτ
  have hev_pair : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      τ ∈ Set.Ioi (0 : ℝ) ∧
        normL2Disk (fun x => w τ x / τ - 2 * inner ℝ x (liftRollB0 x)) < Msrc / 2 :=
    Filter.Eventually.and self_mem_nhdsWithin hev_small
  obtain ⟨τ₀, hτ₀_pos, hτ₀_small⟩ := hev_pair.exists
  have hw_τ₀_pos : 0 < normL2Disk (w τ₀) := by
    -- Triangle inequality: `Msrc ≤ normL2Disk (w τ₀ / τ₀) + normL2Disk (w τ₀ / τ₀ - 2 x · b₀)`
    have htri : Msrc ≤ normL2Disk (fun x => w τ₀ x / τ₀) +
        normL2Disk (fun x => w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)) := by
      have hf1 : ContinuousOn (fun x => w τ₀ x / τ₀) ClosedDisk :=
        (hw_sm τ₀ (le_of_lt hτ₀_pos)).continuousOn.div_const τ₀
      have hf2 : ContinuousOn (fun x => 2 * inner ℝ x (liftRollB0 x)) ClosedDisk :=
        (continuous_const.mul (continuous_id.inner liftRollB0_contDiff.continuous)).continuousOn
      have hdiff_c : ContinuousOn (fun x => w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)) ClosedDisk :=
        hf1.sub hf2
      have hi1 : IntegrableOn (fun x => ‖w τ₀ x / τ₀‖ ^ 2) Disk :=
        (hf1.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
      have hi2 : IntegrableOn (fun x => ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖ ^ 2) Disk :=
        (hdiff_c.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
      have hi12 : IntegrableOn (fun x => ‖w τ₀ x / τ₀‖ * ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖) Disk :=
        (hf1.norm.mul hdiff_c.norm).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
      have hi_src : IntegrableOn (fun x => ‖2 * inner ℝ x (liftRollB0 x)‖ ^ 2) Disk :=
        (hf2.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
      have hcs : (∫ x in Disk, ‖w τ₀ x / τ₀‖ * ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖) ≤
          normL2Disk (fun x => w τ₀ x / τ₀) *
            normL2Disk (fun x => w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)) := by
        -- Apply quadratic CS directly
        set A := normL2DiskSq (fun x => w τ₀ x / τ₀)
        set B := normL2DiskSq (fun x => w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x))
        set C := ∫ x in Disk, ‖w τ₀ x / τ₀‖ * ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖
        have hC_nn : 0 ≤ C := setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => by positivity
        have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := fun t => by
          have h12 : IntegrableOn (fun x => t ^ 2 * ‖w τ₀ x / τ₀‖ ^ 2 +
              2 * t * (‖w τ₀ x / τ₀‖ * ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖)) Disk :=
            (hi1.const_mul _).add (hi12.const_mul _)
          have heq : t ^ 2 * A + 2 * t * C + B =
              ∫ x in Disk, (t * ‖w τ₀ x / τ₀‖ + ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖) ^ 2 := by
            dsimp only [A, B, C, normL2DiskSq]
            rw [← integral_const_mul, ← integral_const_mul,
              ← integral_add (hi1.const_mul _) (hi12.const_mul _), ← integral_add h12 hi2]
            exact setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by ring
          rw [heq]; exact setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => sq_nonneg _
        have hCS : C ^ 2 ≤ A * B := by
          by_cases hA : A = 0
          · have hC0 : C = 0 := by
              by_contra hne
              have h := hq (-(B + 1) / (2 * C))
              rw [hA, mul_zero, zero_add] at h
              have : 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by field_simp [hne]; ring
              linarith
            rw [hC0, hA]; norm_num
          · have hApos : 0 < A := lt_of_le_of_ne (normL2DiskSq_nonneg _) (Ne.symm hA)
            have h := hq (-C / A)
            have : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
              field_simp [hA]; ring
            rw [this, div_nonneg_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        unfold normL2Disk
        rw [← Real.sqrt_mul (normL2DiskSq_nonneg _)]
        exact (Real.le_sqrt hC_nn (mul_nonneg (normL2DiskSq_nonneg _) (normL2DiskSq_nonneg _))).mpr hCS
      have hsq : normL2DiskSq (fun x => 2 * inner ℝ x (liftRollB0 x)) ≤
          (normL2Disk (fun x => w τ₀ x / τ₀) +
            normL2Disk (fun x => w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x))) ^ 2 := by
        have hpt_sq : ∀ x ∈ Disk,
            ‖2 * inner ℝ x (liftRollB0 x)‖ ^ 2 ≤
              ‖w τ₀ x / τ₀‖ ^ 2 + 2 * (‖w τ₀ x / τ₀‖ * ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖) +
                ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖ ^ 2 := fun x _ => by
          have h1 : ‖2 * inner ℝ x (liftRollB0 x)‖ ≤
              ‖w τ₀ x / τ₀‖ + ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖ := by
            calc ‖2 * inner ℝ x (liftRollB0 x)‖
                = ‖w τ₀ x / τ₀ - (w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x))‖ := by congr 1; ring
              _ ≤ ‖w τ₀ x / τ₀‖ + ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖ := norm_sub_le _ _
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith
        have h12 : IntegrableOn (fun x => ‖w τ₀ x / τ₀‖ ^ 2 +
            2 * (‖w τ₀ x / τ₀‖ * ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖)) Disk :=
          hi1.add (hi12.const_mul 2)
        have hint_le : normL2DiskSq (fun x => 2 * inner ℝ x (liftRollB0 x)) ≤
            normL2DiskSq (fun x => w τ₀ x / τ₀) +
              2 * (∫ x in Disk, ‖w τ₀ x / τ₀‖ * ‖w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)‖) +
              normL2DiskSq (fun x => w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)) := by
          unfold normL2DiskSq
          rw [← integral_const_mul, ← integral_add hi1 (hi12.const_mul 2), ← integral_add h12 hi2]
          exact setIntegral_mono_on hi_src (h12.add hi2) disk_isOpen.measurableSet hpt_sq
        have hsq1 : normL2DiskSq (fun x => w τ₀ x / τ₀) = normL2Disk (fun x => w τ₀ x / τ₀) ^ 2 :=
          (Real.sq_sqrt (normL2DiskSq_nonneg _)).symm
        have hsq2 : normL2DiskSq (fun x => w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)) =
            normL2Disk (fun x => w τ₀ x / τ₀ - 2 * inner ℝ x (liftRollB0 x)) ^ 2 :=
          (Real.sq_sqrt (normL2DiskSq_nonneg _)).symm
        nlinarith
      exact (Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩)
    have hscale : normL2Disk (fun x => w τ₀ x / τ₀) = normL2Disk (w τ₀) / τ₀ := by
      unfold normL2Disk normL2DiskSq
      have h1 : (∫ x in Disk, ‖w τ₀ x / τ₀‖ ^ 2) = τ₀⁻¹ ^ 2 * ∫ x in Disk, ‖w τ₀ x‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
        rw [div_eq_inv_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ₀_pos), mul_pow]
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (inv_pos.mpr hτ₀_pos)), div_eq_inv_mul]
    rw [hscale] at htri
    have hgt : Msrc / 2 < normL2Disk (w τ₀) / τ₀ := by linarith
    have hmul := (lt_div_iff₀ hτ₀_pos).mp hgt
    have hτ₀_pos' : 0 < τ₀ := hτ₀_pos
    nlinarith
  set ρ : ℝ := (Real.sqrt L / 2) * normL2Disk (w τ₀)
  have hρ : 0 < ρ := by positivity
  set C : ℕ → ℝ := fun m => normHmPipe L m (fun x => mkSpace3 (liftRollB0 x) 0)
  have hC : ∀ m : ℕ, 0 < C m := fun m => liftRollB0_Hm_pos hL m
  refine ⟨ρ, hρ, τ₀, hτ₀_pos, C, hC, fun ν hν => ?_⟩
  let u : ℝ → Space2 → Space3 := fun t x => mkSpace3 (ν • b (ν * t) x) (w (ν * t) x)
  let p : ℝ → Space2 → ℝ := fun t x => ν ^ 2 * π (ν * t) x
  have hstrong : IsGlobalStrongAxIndepPertNS L ν u p :=
    rescaled_isGlobalStrongAxIndepPertNS hL hν hb_sm hw_sm hb0 hw0 hdiv hnoslip
      hb_eq hw_eq hb_econt hw_econt hb_en hw_en
  have hu0 : u 0 = fun x => ν • mkSpace3 (liftRollB0 x) 0 := by
    ext x i; fin_cases i <;> simp [u, mkSpace3, hb0 x, hw0 x]
  have hcd3 : ContDiff ℝ ∞ (fun x => mkSpace3 (liftRollB0 x) 0) := by
    have h0 : ContDiff ℝ ∞ (fun x => liftRollB0 x 0) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp liftRollB0_contDiff
    have h1 : ContDiff ℝ ∞ (fun x => liftRollB0 x 1) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp liftRollB0_contDiff
    have hsum : ContDiff ℝ ∞ (fun x => (liftRollB0 x 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (liftRollB0 x 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) :=
      (h0.smul contDiff_const).add (h1.smul contDiff_const)
    have heq : (fun x => (liftRollB0 x 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (liftRollB0 x 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
        (fun x => mkSpace3 (liftRollB0 x) 0) := by
      ext x i; fin_cases i <;> simp [mkSpace3]
    exact heq ▸ hsum
  refine ⟨u, p, hstrong, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Smoothness of initial datum `u 0`
    rw [hu0]
    exact hcd3.const_smul ν
  · -- Incompressibility of initial datum `u 0` on `Disk`
    intro x hx
    have htr : (fun y => transVec (u 0 y)) = fun y => ν • liftRollB0 y := by
      ext y i; fin_cases i <;> simp [u, transVec, mkSpace3, hb0 y]
    rw [htr]
    unfold div2 partial2
    have h0 : fderiv ℝ (fun y => (ν • liftRollB0 y) 0) x =
        ν • fderiv ℝ (fun y => liftRollB0 y 0) x := by
      have hd := (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp
        liftRollB0_contDiff).differentiable (by simp) x)
      exact fderiv_const_mul hd ν
    have h1 : fderiv ℝ (fun y => (ν • liftRollB0 y) 1) x =
        ν • fderiv ℝ (fun y => liftRollB0 y 1) x := by
      have hd := (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp
        liftRollB0_contDiff).differentiable (by simp) x)
      exact fderiv_const_mul hd ν
    rw [h0, h1]
    simp
    have hd := liftRollB0_div_free x hx
    unfold div2 partial2 at hd
    linear_combination ν * hd
  · -- No-slip boundary condition for initial datum `u 0` on `∂𝔻`
    intro x hx
    have hnot : x ∉ Disk := by
      change ¬ (x 0 ^ 2 + x 1 ^ 2 < 1)
      linarith
    have hb0x : liftRollB0 x = 0 := by
      by_contra hne
      exact hnot (liftRollB0_tsupport (subset_tsupport liftRollB0 hne))
    rw [hu0]
    ext i; fin_cases i <;> simp [mkSpace3, hb0x]
  · -- Initial-datum attainment `u(t) → u(0)` in `L²` as `t → 0+`
    have hb_diff_lim : Tendsto (fun τ => normL2DiskSq (fun x => b τ x - b 0 x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
      have huc : UniformContinuousOn (Function.uncurry b) (Set.Icc (0 : ℝ) 1 ×ˢ ClosedDisk) :=
        (isCompact_Icc.prod closedDisk_isCompact).uniformContinuousOn_of_continuous hb_cont
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set V : ℝ := (volume Disk).toReal
      have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
      set ε' : ℝ := Real.sqrt (ε / (2 * (V + 1)))
      have hε' : 0 < ε' := Real.sqrt_pos.mpr (by positivity)
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ0, hδ0, hδ_uc⟩ := huc ε' hε'
      refine ⟨min δ0 1, lt_min hδ0 zero_lt_one, fun τ hτ_pos hτ_dist => ?_⟩
      have hτ0 : 0 < τ := hτ_pos
      have hτ1 : τ ≤ 1 := by
        have : |τ| < min δ0 1 := by simpa [Real.dist_eq] using hτ_dist
        rw [abs_of_pos hτ0] at this
        exact le_of_lt (lt_of_lt_of_le this (min_le_right _ _))
      have hτδ : τ < δ0 := by
        have : |τ| < min δ0 1 := by simpa [Real.dist_eq] using hτ_dist
        rw [abs_of_pos hτ0] at this
        exact lt_of_lt_of_le this (min_le_left _ _)
      have hpt : ∀ x ∈ Disk, ‖b τ x - b 0 x‖ ≤ ε' := by
        intro x hx
        have hmem1 : (τ, x) ∈ Set.Icc (0 : ℝ) 1 ×ˢ ClosedDisk :=
          ⟨⟨le_of_lt hτ0, hτ1⟩, disk_subset_closedDisk hx⟩
        have hmem2 : (0, x) ∈ Set.Icc (0 : ℝ) 1 ×ˢ ClosedDisk :=
          ⟨⟨le_rfl, zero_le_one⟩, disk_subset_closedDisk hx⟩
        have hd : dist (τ, x) (0, x) < δ0 := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
            abs_of_pos hτ0]
          exact hτδ
        exact le_of_lt (by simpa [dist_eq_norm] using hδ_uc (τ, x) hmem1 (0, x) hmem2 hd)
      have hcont_bτ : ContinuousOn (fun x => b τ x - b 0 x) ClosedDisk :=
        (hb_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx =>
          ⟨⟨le_of_lt hτ0, hτ1⟩, hx⟩).sub
          (hb_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx =>
            ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
      have hsq_le : normL2DiskSq (fun x => b τ x - b 0 x) ≤ ε' ^ 2 * V := by
        unfold normL2DiskSq
        calc ∫ x in Disk, ‖b τ x - b 0 x‖ ^ 2
            ≤ ∫ _x in Disk, ε' ^ 2 :=
              setIntegral_mono_on
                ((hcont_bτ.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk)
                (integrableOn_const (by rw [disk_eq_ball]; exact measure_ball_lt_top.ne))
                disk_isOpen.measurableSet (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2)
          _ = ε' ^ 2 * V := by rw [setIntegral_const, Measure.real_def, smul_eq_mul]; dsimp only [V]; ring
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (normL2DiskSq_nonneg _)]
      have hε'sq : ε' ^ 2 = ε / (2 * (V + 1)) := Real.sq_sqrt (by positivity)
      have hV1 : 0 < V + 1 := by linarith
      calc normL2DiskSq (fun x => b τ x - b 0 x)
          ≤ ε' ^ 2 * V := hsq_le
        _ ≤ ε' ^ 2 * (V + 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = ε / 2 := by rw [hε'sq]; field_simp [ne_of_gt hV1]
        _ < ε := half_lt_self hε
    have hw_lim : Tendsto (fun τ => normL2DiskSq (w τ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
      have h0 : normL2DiskSq (w 0) = 0 := by
        unfold normL2DiskSq
        have : (fun x => ‖w 0 x‖ ^ 2) = fun _ => (0 : ℝ) := by ext x; simp [hw0 x]
        rw [this]; simp
      have hc : Tendsto (fun s => normL2DiskSq (w s))
          (nhdsWithin (0 : ℝ) (Set.Ici 0)) (𝓝 (normL2DiskSq (w 0))) :=
        hw_econt 0 Set.self_mem_Ici
      rw [h0] at hc
      exact hc.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hmul_lim : Tendsto (fun t : ℝ => ν * t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : ContinuousAt (fun t : ℝ => ν * t) 0 :=
          (continuous_const.mul continuous_id).continuousAt
        have ht0 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hν ht
    have hsq_lim : Tendsto (fun t => normL2PipeSq L (fun x => u t x - u 0 x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
      have hcomb : Tendsto (fun t => L * (ν ^ 2 * normL2DiskSq (fun x => b (ν * t) x - b 0 x) +
          normL2DiskSq (w (ν * t)))) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
        have h1 := (hb_diff_lim.comp hmul_lim).const_mul (ν ^ 2)
        have h2 := hw_lim.comp hmul_lim
        simpa using (h1.add h2).const_mul L
      refine hcomb.congr' ?_
      have hev_lt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 / ν :=
        nhdsWithin_le_nhds (Iio_mem_nhds (div_pos zero_lt_one hν))
      filter_upwards [self_mem_nhdsWithin, hev_lt] with t ht htl
      have hνt_pos : 0 < ν * t := mul_pos hν ht
      have hνt_le : ν * t ≤ 1 := by
        have := (lt_div_iff₀ hν).mp htl
        linarith
      unfold normL2PipeSq normL2DiskSq
      congr 1
      have hcont_b : ContinuousOn (fun x => b (ν * t) x - b 0 x) ClosedDisk :=
        (hb_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx =>
          ⟨⟨le_of_lt hνt_pos, hνt_le⟩, hx⟩).sub
          (hb_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx =>
            ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
      have hi_b : IntegrableOn (fun x => ‖b (ν * t) x - b 0 x‖ ^ 2) Disk :=
        (hcont_b.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
      have hi_w : IntegrableOn (fun x => ‖w (ν * t) x‖ ^ 2) Disk :=
        ((hw_sm (ν * t) (le_of_lt hνt_pos)).continuousOn.norm.pow 2).integrableOn_compact
          (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
      rw [← integral_const_mul, ← integral_add (hi_b.const_mul (ν ^ 2)) hi_w]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
      dsimp only
      have hdiff_eq : u t x - u 0 x = mkSpace3 (ν • (b (ν * t) x - b 0 x)) (w (ν * t) x) := by
        ext i; fin_cases i <;> simp [u, mkSpace3, hw0 x] <;> ring
      simp only [hdiff_eq, norm_sq_mkSpace3, norm_smul, Real.norm_eq_abs, abs_of_pos hν,
        sq_abs, mul_pow]
    have hsqrt_lim := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq_lim
    simpa [normL2Pipe, Function.comp_def] using hsqrt_lim
  · -- Exact `H^m` scaling `normHmPipe L m (u 0) = C m * ν`
    intro m
    unfold normHmPipe normHmPipeSq
    dsimp only [C]
    unfold normHmPipe normHmPipeSq
    have hsq : L * ∑ j ∈ Finset.range (m + 1), ∫ x in Disk, ‖iteratedFDeriv ℝ j (u 0) x‖ ^ 2 =
        (L * ∑ j ∈ Finset.range (m + 1),
          ∫ x in Disk, ‖iteratedFDeriv ℝ j (fun x => mkSpace3 (liftRollB0 x) 0) x‖ ^ 2) * ν ^ 2 := by
      rw [hu0, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_mul_const]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
      have hsmul_eq : (fun x => ν • mkSpace3 (liftRollB0 x) 0) =
          ν • (fun x => mkSpace3 (liftRollB0 x) 0) := rfl
      rw [hsmul_eq, iteratedFDeriv_const_smul_apply (hcd3.contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_eq_abs, abs_of_pos hν, mul_pow, mul_comm]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1),
        ∫ x in Disk, ‖iteratedFDeriv ℝ j (fun x => mkSpace3 (liftRollB0 x) 0) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => sq_nonneg _
    rw [hsq, Real.sqrt_mul (mul_nonneg (le_of_lt hL) hsum_nn), Real.sqrt_sq (le_of_lt hν)]
  · -- Excursion `normL2Pipe L (u (τ₀ / ν)) > ρ`
    have hντ : ν * (τ₀ / ν) = τ₀ := mul_div_cancel₀ τ₀ (ne_of_gt hν)
    have hge : Real.sqrt L * normL2Disk (w τ₀) ≤ normL2Pipe L (u (τ₀ / ν)) := by
      unfold normL2Pipe normL2PipeSq normL2Disk
      rw [← Real.sqrt_mul (le_of_lt hL)]
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (le_of_lt hL))
      unfold normL2DiskSq
      have hw_int : IntegrableOn (fun x => ‖w τ₀ x‖ ^ 2) Disk :=
        ((hw_sm τ₀ (le_of_lt hτ₀_pos)).continuousOn.norm.pow 2).integrableOn_compact
          (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
      have hu_int : IntegrableOn (fun x => ‖u (τ₀ / ν) x‖ ^ 2) Disk :=
        ((hstrong.smooth_space (τ₀ / ν) (div_pos hτ₀_pos hν)).continuousOn.norm.pow 2).integrableOn_compact
          (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
      refine setIntegral_mono_on hw_int hu_int disk_isOpen.measurableSet fun x _ => ?_
      dsimp only [u]
      rw [hντ, norm_sq_mkSpace3, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖ν • b τ₀ x‖]
    have hlt : ρ < Real.sqrt L * normL2Disk (w τ₀) := by
      dsimp only [ρ]
      have : 0 < Real.sqrt L * normL2Disk (w τ₀) := mul_pos (Real.sqrt_pos.mpr hL) hw_τ₀_pos
      linarith
    exact lt_of_lt_of_le hlt hge
  · -- Decay `normL2Pipe L (u t) → 0` as `t → ∞`
    have ⟨htrans, haxial⟩ := strong_axindep_decay_bounds hL hν hstrong
    have hνl : 0 < ν * lambda1Disk := mul_pos hν lambda1Disk_pos
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(ν * lambda1Disk * t))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ => -(ν * lambda1Disk * t)) atTop atBot := by
        simpa [neg_mul] using (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hνl))
      exact Real.tendsto_exp_atBot.comp hneg
    have htexp0 : Tendsto (fun t : ℝ => t * Real.exp (-(ν * lambda1Disk * t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s * Real.exp (-s)) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
      have h2 := (h1.comp (tendsto_id.const_mul_atTop hνl)).const_mul (ν * lambda1Disk)⁻¹
      rw [mul_zero] at h2
      refine h2.congr fun t => ?_
      dsimp only [Function.comp_apply, id_eq]
      have hne_ν : ν ≠ 0 := ne_of_gt hν
      have hne_l : lambda1Disk ≠ 0 := ne_of_gt lambda1Disk_pos
      field_simp [hne_ν, hne_l]
    have hrhs : Tendsto (fun t : ℝ =>
        Real.sqrt L * (Real.exp (-(ν * lambda1Disk * t)) * normL2Disk (fun x => transVec (u 0 x)) +
          Real.exp (-(ν * lambda1Disk * t)) * normL2Disk (fun x => u 0 x 2) +
          2 * (t * Real.exp (-(ν * lambda1Disk * t))) * normL2Disk (fun x => transVec (u 0 x))))
        atTop (𝓝 0) := by
      have h1 := hexp0.mul_const (normL2Disk (fun x => transVec (u 0 x)))
      have h2 := hexp0.mul_const (normL2Disk (fun x => u 0 x 2))
      have h3 := (htexp0.const_mul 2).mul_const (normL2Disk (fun x => transVec (u 0 x)))
      simpa using ((h1.add h2).add h3).const_mul (Real.sqrt L)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsm := hstrong.smooth_space t ht
    have hu2_cont : ContinuousOn (fun x => u t x 2) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hsm.continuousOn
    have hu_perp_cont : ContinuousOn (fun x => transVec (u t x)) ClosedDisk :=
      (transVecCLM.continuous.comp_continuousOn hsm.continuousOn).congr fun x _ => (transVecCLM_apply _).symm
    have hi1 : IntegrableOn (fun x => ‖transVec (u t x)‖ ^ 2) Disk :=
      (hu_perp_cont.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
    have hi2 : IntegrableOn (fun x => ‖u t x 2‖ ^ 2) Disk :=
      (hu2_cont.norm.pow 2).integrableOn_compact (μ := volume) closedDisk_isCompact |>.mono_set disk_subset_closedDisk
    have hsq : normL2DiskSq (u t) =
        normL2DiskSq (fun x => transVec (u t x)) + normL2DiskSq (fun x => u t x 2) := by
      unfold normL2DiskSq
      rw [← integral_add hi1 hi2]
      exact setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => norm_sq_space3_eq (u t x)
    have hsplit : normL2Disk (u t) ≤
        normL2Disk (fun x => transVec (u t x)) + normL2Disk (fun x => u t x 2) := by
      unfold normL2Disk; rw [hsq]
      exact sqrt_add_le_add_sqrt (normL2DiskSq_nonneg _) (normL2DiskSq_nonneg _)
    have hpipe : normL2Pipe L (u t) = Real.sqrt L * normL2Disk (u t) := by
      unfold normL2Pipe normL2PipeSq normL2Disk; exact Real.sqrt_mul (le_of_lt hL) _
    rw [hpipe]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg L)
    have ht1 := htrans t (le_of_lt ht)
    have ht2 := haxial t (le_of_lt ht)
    linarith

end PipeRadialGrowth
