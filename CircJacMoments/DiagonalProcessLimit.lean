module

public import CircJacMoments.TraceConvergence
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The almost-sure trace limit from Proposition 3.7 can be read from the
diagonal sequence. This transports the moment argument of Proposition 3.8
between the array space and the law of the diagonal sequence. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CircJacMoments

noncomputable def diagonalSequenceLimit (x : ℕ → ℝ) : ℝ :=
  limUnder atTop (fun n => diagonalAverage n x)

theorem measurable_diagonalSequenceLimit : Measurable diagonalSequenceLimit :=
  (StronglyMeasurable.limUnder (l := atTop)
    (fun n => (measurable_diagonalAverage n).stronglyMeasurable)).measurable

/-- The limit on the sequence space agrees almost surely with any limit on
the original probability space. -/
theorem ae_diagonalSequenceLimit_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Ω → (ℕ → ℝ)} (hD : Measurable D) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n => diagonalAverage n (D ω)) atTop (𝓝 (L ω))) :
    (∀ᵐ x ∂Measure.map D μ,
      Tendsto (fun n => diagonalAverage n x) atTop (𝓝 (diagonalSequenceLimit x))) ∧
      (fun ω => diagonalSequenceLimit (D ω)) =ᵐ[μ] L := by
  have heq : (fun ω => diagonalSequenceLimit (D ω)) =ᵐ[μ] L := by
    filter_upwards [hL] with ω hω
    exact hω.limUnder_eq
  refine ⟨?_, heq⟩
  refine (ae_map_iff hD.aemeasurable
    (measurableSet_tendsto_fun measurable_diagonalAverage measurable_diagonalSequenceLimit)).2 ?_
  filter_upwards [hL, heq] with ω hω hw
  simpa only [hw] using hω

private theorem measurable_absPower_for_diagonal (p : ℝ) : Measurable (absPower p) := by
  unfold absPower
  fun_prop

/-- Apply the backward conditional-expectation argument on the diagonal
sequence law and transport its conclusion to the original space. -/
theorem diagonalProcess_moments_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {D : Ω → (ℕ → ℝ)} (hD : Measurable D) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n => diagonalAverage n (D ω)) atTop (𝓝 (L ω)))
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) (Measure.map D μ) =
      Measure.map D μ)
    {r t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r)
    (hrankOne : Integrable (fun ω => absPower r (D ω 0)) μ) :
    Integrable (fun ω => absPower t (L ω)) μ ∧
      Tendsto (fun n => ∫ ω, absPower t (diagonalAverage n (D ω)) ∂μ)
        atTop (𝓝 (∫ ω, absPower t (L ω) ∂μ)) := by
  obtain ⟨hmap, heq⟩ := ae_diagonalSequenceLimit_map hD hL
  have hpowr : Measurable (fun x : ℕ → ℝ => absPower r (x 0)) :=
    (measurable_absPower_for_diagonal r).comp (measurable_pi_apply 0)
  have hrankOneMap : Integrable (fun x : ℕ → ℝ => absPower r (x 0)) (Measure.map D μ) :=
    (integrable_map_measure hpowr.aestronglyMeasurable hD.aemeasurable).2 hrankOne
  obtain ⟨hlimit, htendsto⟩ :=
    diagonalAverage_moments_tendsto hswap hmap hr ht htr hrankOneMap
  have hpow : Measurable (absPower t) := measurable_absPower_for_diagonal t
  have hpowEq := heq.fun_comp (absPower t)
  refine ⟨(hlimit.comp_aemeasurable hD.aemeasurable).congr hpowEq, ?_⟩
  have havg (n : ℕ) :
      (∫ x, absPower t (diagonalAverage n x) ∂Measure.map D μ) =
        ∫ ω, absPower t (diagonalAverage n (D ω)) ∂μ :=
    integral_map hD.aemeasurable (hpow.comp (measurable_diagonalAverage n)).aestronglyMeasurable
  have hlimInt :
      (∫ x, absPower t (diagonalSequenceLimit x) ∂Measure.map D μ) = ∫ ω, absPower t (L ω) ∂μ := calc
    _ = ∫ ω, absPower t (diagonalSequenceLimit (D ω)) ∂μ :=
      integral_map hD.aemeasurable (hpow.comp measurable_diagonalSequenceLimit).aestronglyMeasurable
    _ = _ := integral_congr_ae hpowEq
  simpa only [havg, hlimInt] using htendsto

end CircJacMoments
