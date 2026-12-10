module

public import CircJacMoments.HuaPickrellTraceLimit
public import CircJacMoments.CircularConvergence
public import CircJacMoments.DiagonalProcessLimit
public import CircJacMoments.HuaPickrellIntegrability
public import OrbitalBeta.Foundations.CoherentDiagonalExchangeability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proposition 3.11. The diagonal of each coherent Hua–Pickrell array
telescopes to the row trace. Its normalized moments therefore converge
by the backward conditional-expectation argument of Proposition 3.8. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace CircJacMoments

noncomputable section

open OrbitalBetaRandomEntire

private theorem sum_diagonal_eq_rowSum (a : OrbitalBeta.Draft.Array) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), OrbitalBeta.Draft.diagonal a i) =
      OrbitalBeta.Draft.rowSum (a n) := by
  induction n with
  | zero => simp [OrbitalBeta.Draft.diagonal]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [OrbitalBeta.Draft.diagonal]
      ring

def nativeDiagonalSequence (a : OV.InterlacingArray) : ℕ → ℝ :=
  OrbitalBeta.Draft.diagonal (forgetArray a)

theorem measurable_nativeDiagonalSequence : Measurable nativeDiagonalSequence :=
  OrbitalBeta.Foundations.measurable_diagonalSequence.comp measurable_forgetArray

theorem nativeDiagonalSequence_zero (a : OV.InterlacingArray) :
    nativeDiagonalSequence a 0 = (a.row 1).sum :=
  rfl

theorem nativeDiagonalAverage_eq (a : OV.InterlacingArray) (n : ℕ) :
    diagonalAverage n (nativeDiagonalSequence a) = (a.row (n + 1)).sum / ((n + 1 : ℕ) : ℝ) := by
  unfold diagonalAverage nativeDiagonalSequence
  rw [sum_diagonal_eq_rowSum, Nat.cast_add, Nat.cast_one]
  rfl

theorem nativeCoherent_diagonalLaw_swap (t : OrbitalBeta.Draft.PositiveTheta)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) (i j : ℕ) :
    Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j)
        (Measure.map nativeDiagonalSequence (M : Measure OV.InterlacingArray)) =
      Measure.map nativeDiagonalSequence (M : Measure OV.InterlacingArray) := by
  have h := OrbitalBeta.coherent_diagonalLaw_map_swap t (forgetLaw M)
    (coherent_forgetLaw t M hM) i j
  unfold nativeDiagonalSequence
  simpa only [OrbitalBeta.Foundations.diagonalLaw, forgetLaw_coe,
    Measure.map_map OrbitalBeta.Foundations.measurable_diagonalSequence measurable_forgetArray,
    Function.comp_def] using h

private theorem measurable_hp_moment_power (p : ℝ) : Measurable (absPower p) := by
  unfold absPower
  fun_prop

private theorem integrable_nativeHuaPickrell_rank_one (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) {r : ℝ} (hr : -1 < r) (hrt : r < 2 * τ.value.re + 1) :
    Integrable (fun a => absPower r (nativeDiagonalSequence a 0))
      (nativeHuaPickrellArrayLaw β hβ τ : Measure OV.InterlacingArray) := by
  have hfinite : Integrable (fun x : Tuple 1 => absPower r (trace x))
      (huaPickrellLaw 1 β τ.value) :=
    integrable_absPower_trace_huaPickrellLaw (by decide) hβ.le τ.admissible hr hrt
  have hm : Integrable (absPower r) (Measure.map trace (huaPickrellLaw 1 β τ.value)) :=
    (integrable_map_measure (measurable_hp_moment_power r).aestronglyMeasurable
      measurable_trace.aemeasurable).2 hfinite
  rw [← map_nativeHuaPickrell_rowSum 1 β hβ τ] at hm
  have hn := hm.comp_aemeasurable
    ((measurable_nativeRowSum.comp (OV.InterlacingArray.measurable_row 1)).aemeasurable)
  simpa only [Function.comp_def, nativeDiagonalSequence_zero] using hn

/-- The Hua–Pickrell trace limit has the convergent absolute moments in Proposition 3.11. -/
theorem huaPickrellTraceLimitLaw_moments_tendsto (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) (hτ : 0 < τ.value.re)
    {p : ℝ} (hp : 0 ≤ p) (hpt : p < 2 * τ.value.re + 1) :
    Integrable (absPower p) (huaPickrellTraceLimitLaw β hβ τ : Measure ℝ) ∧
      Tendsto (fun N : ℕ => ∫ x, absPower p (trace x / (N : ℝ)) ∂huaPickrellLaw N β τ.value)
        atTop (𝓝 (∫ x, absPower p x ∂(huaPickrellTraceLimitLaw β hβ τ : Measure ℝ))) := by
  let M := nativeHuaPickrellArrayLaw β hβ τ
  let X : OV.InterlacingArray → ℝ := fun a => (nativeArrayBoundary a).gamma1
  have hX : Measurable X :=
    OV.Parameters.continuous_gamma1.measurable.comp measurable_nativeArrayBoundary
  have hL : ∀ᵐ a ∂(M : Measure OV.InterlacingArray),
      Tendsto (fun n => diagonalAverage n (nativeDiagonalSequence a)) atTop (𝓝 (X a)) := by
    filter_upwards [ae_nativeHuaPickrell_trace_tendsto β hβ τ] with a ha
    simpa only [Function.comp_def, nativeDiagonalAverage_eq] using ha.comp (tendsto_add_atTop_nat 1)
  let r : ℝ := max 1 p
  have hr : 1 ≤ r := le_max_left _ _
  have hpr : p ≤ r := le_max_right _ _
  have hrt : r < 2 * τ.value.re + 1 := max_lt (by linarith) hpt
  obtain ⟨hInt, hTendsto⟩ := diagonalProcess_moments_tendsto
    (μ := (M : Measure OV.InterlacingArray)) measurable_nativeDiagonalSequence hL
    (nativeCoherent_diagonalLaw_swap (ensembleTheta β hβ) M
      (nativeHuaPickrellArrayLaw_coherent β hβ τ)) hr hp hpr
    (integrable_nativeHuaPickrell_rank_one β hβ τ (by linarith) hrt)
  have hPower := measurable_hp_moment_power p
  change Integrable (absPower p) (Measure.map X (M : Measure OV.InterlacingArray)) ∧
    Tendsto (fun N : ℕ => ∫ x, absPower p (trace x / (N : ℝ)) ∂huaPickrellLaw N β τ.value)
      atTop (𝓝 (∫ x, absPower p x ∂Measure.map X (M : Measure OV.InterlacingArray)))
  refine ⟨(integrable_map_measure hPower.aestronglyMeasurable hX.aemeasurable).2 hInt, ?_⟩
  rw [integral_map hX.aemeasurable hPower.aestronglyMeasurable]
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [nativeDiagonalAverage_eq,
    integral_huaPickrell_averagedTrace_eq_native β hβ τ hPower] using hTendsto

theorem tendsto_huaPickrellMoment_div_rpow (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) (hτ : 0 < τ.value.re)
    {p : ℝ} (hp : 0 ≤ p) (hpt : p < 2 * τ.value.re + 1) :
    Tendsto (fun N : ℕ => huaPickrellMoment N β τ.value p / (N : ℝ) ^ p)
      atTop (𝓝 (∫ x, absPower p x ∂(huaPickrellTraceLimitLaw β hβ τ : Measure ℝ))) := by
  have h := (huaPickrellTraceLimitLaw_moments_tendsto β hβ τ hτ hp hpt).2
  have hg (N : ℕ) (x : Tuple N) :
      absPower p (trace x / (N : ℝ)) = absPower p (trace x) / (N : ℝ) ^ p := by
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    simp only [absPower, abs_div, abs_of_nonneg hN, Real.div_rpow (abs_nonneg _) hN]
  simpa only [hg, integral_div, huaPickrellMoment] using h

/-- Section 3 supplies the Hua–Pickrell limit and its moments throughout the
domains. The convergence part of (5) then needs Proposition 2.3. -/
theorem theorem1_1Convergence_of_proposition2_3 (hnorm : Proposition2_3) :
    Theorem1_1Convergence := by
  apply theorem1_1Convergence_of_traceLimits hnorm
  intro β hβ
  have hex (τ : ℂ) : ∃ μ : ProbabilityMeasure ℝ,
      -(1 / 2 : ℝ) < τ.re → IsHuaPickrellLimit β τ μ := by
    by_cases hτ : -(1 / 2 : ℝ) < τ.re
    · exact ⟨huaPickrellTraceLimitLaw β hβ ⟨τ, hτ⟩,
        fun _ => isHuaPickrellLimit_huaPickrellTraceLimitLaw β hβ ⟨τ, hτ⟩⟩
    · exact ⟨⟨Measure.dirac 0, inferInstance⟩, fun h => (hτ h).elim⟩
  let X (τ : ℂ) := Classical.choose (hex τ)
  have hweak (τ : ℂ) := Classical.choose_spec (hex τ)
  refine ⟨X, hweak, ?_⟩
  intro τ p hτ hp hpt
  have hτ' : -(1 / 2 : ℝ) < τ.re := by linarith
  have heq : X τ = huaPickrellTraceLimitLaw β hβ ⟨τ, hτ'⟩ :=
    isTraceLimitLaw_unique (hweak τ hτ') (isHuaPickrellLimit_huaPickrellTraceLimitLaw β hβ ⟨τ, hτ'⟩)
  rw [heq]
  exact huaPickrellTraceLimitLaw_moments_tendsto β hβ ⟨τ, hτ'⟩ hτ hp hpt

end
end CircJacMoments
