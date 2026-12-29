-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipeRadialGrowth.Defs.Core
public import PipeRadialGrowth.Proofs.VorticityAndAdjoint
public import PipeRadialGrowth.Proofs.ExpansionAndMain
public import PipeRadialGrowth.Proofs.RadialGain
public import PipeRadialGrowth.Proofs.NonlinearLiftUp

/-!
# Formal statements of the main results of the paper (version v1)

All theorem numbers refer to version v1 of the paper
*Radial Velocity in Linearized Pipe Flow Can Grow by the Cube Root of the Reynolds Number at Prescribed Times*.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PipeRadialGrowth

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## Lemma 2.1: Localized reverse-time adjoint observation identity `(2.3)` -/

theorem lemma_2_1_localized_adjoint (F : ModalLinearFlow)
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
          C * Real.exp (-(c / h ^ 2)) * modalHk R₀ (modalZ k R₀) :=
  lemma_2_1_localized_adjoint_proof F hψ hζ hζ_one hK hK0 ha₀ ha

/-! ## Theorem 1.1: Sharp leading operator norm `(1.4)`, expansion `(3.3)`, first-order pairing `(1.6)` -/

theorem theorem_1_1_sharp_norm (F : ModalLinearFlow)
    {ψ : ℝ → ℂ} (hψ : IsRadialCore ψ)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0 : ℝ) ∉ K)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) :
    ∃ C > 0, ∃ ν₀ > 0,
      ∀ ν ∈ Set.Ioo (0 : ℝ) ν₀, ∀ k ∈ K, ∀ a ∈ Set.Icc a₀ a₁,
        let h := ν ^ (1 / 3 : ℝ)
        |h * modalOpNorm ν k a ψ F -
          |k| * a * radL2 (fun r => ((radBaseB' k r * expFactor k a r : ℝ) : ℂ) * ψ r)| ≤
          C * h :=
  theorem_1_1_sharp_norm_proof F hψ hK hK0 ha₀ ha

theorem theorem_1_1_expansion (F : ModalLinearFlow) (N : ℕ)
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
          C * h ^ (N + 1) :=
  theorem_1_1_expansion_proof F N hψ hχ hK hK0 ha₀ ha

theorem theorem_1_1_first_order (F : ModalLinearFlow)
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
          C * h :=
  theorem_1_1_first_order_proof F hψ hχ hK hK0 ha₀ ha

/-! ## Corollary 1.2: Radial velocity gain `≥ c ν^{-1/3}` in periodic and infinite pipes -/

theorem corollary_1_2_periodic (P : PipeLinearEvolution)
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
            c * ν ^ (-(1 / 3 : ℝ)) :=
  corollary_1_2_periodic_proof P ha hL

theorem corollary_1_2_infinite (P : PipeLinearEvolution)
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
            c * ν ^ (-(1 / 3 : ℝ)) :=
  corollary_1_2_infinite_proof P ha hk₀ hk

/-! ## Proposition 4.1: Nonlinear lift-up excursion, decay, and small-data bound -/

theorem proposition_4_1_excursion_decay (NS : AxiallyIndependentNSSystem)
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
        Tendsto (fun t => normL2Pipe L (u t)) atTop (nhds 0) :=
  proposition_4_1_excursion_decay_proof NS hL

theorem proposition_4_1_small_data
    {L : ℝ} (hL : 0 < L)
    (u : ℝ → ℝ → Space2 → Space3) (p : ℝ → ℝ → Space2 → ℝ)
    (hsol : ∀ ν > 0, IsGlobalStrongAxIndepPertNS L ν (u ν) (p ν))
    (hsmall : Tendsto (fun ν => normL2Pipe L (u ν 0) / ν)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) :
    Tendsto (fun ν => ⨆ t : Set.Ici (0 : ℝ), normL2Pipe L (u ν t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
  proposition_4_1_small_data_proof hL u p hsol hsmall

end PipeRadialGrowth
