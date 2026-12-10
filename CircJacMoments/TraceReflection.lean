module

public import CircJacMoments.EnsembleMeasures
public import CircJacMoments.Targets
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Reflection symmetry for the real-parameter Hua–Pickrell trace, as used
immediately before Proposition 3.11. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction Topology

namespace CircJacMoments

theorem huaPickrellWeight_neg {N : ℕ} (β τ : ℝ) (x : Tuple N) :
    huaPickrellWeight β (τ : ℂ) (-x) = huaPickrellWeight β (τ : ℂ) x := by
  simp only [huaPickrellWeight, Complex.ofReal_im, mul_zero, zero_mul, Real.exp_zero, mul_one,
    Pi.neg_apply, neg_sub_neg, abs_sub_comm, neg_sq]

theorem map_neg_rawHuaPickrellLaw (N : ℕ) (β τ : ℝ) :
    Measure.map (fun x : Tuple N => -x) (rawHuaPickrellLaw N β (τ : ℂ)) =
      rawHuaPickrellLaw N β (τ : ℂ) := by
  have hneg := Measure.measurePreserving_neg (volume : Measure (Tuple N))
  let w := fun x : Tuple N => ENNReal.ofReal (huaPickrellWeight β (τ : ℂ) x)
  have hw : Measurable w := (measurable_huaPickrellWeight β τ).ennreal_ofReal
  change Measure.map Neg.neg ((volume.restrict Set.univ).withDensity w) =
    (volume.restrict Set.univ).withDensity w
  rw [Measure.restrict_univ]
  ext s hs
  rw [Measure.map_apply hneg.measurable hs, withDensity_apply w (hneg.measurable hs),
    withDensity_apply w hs, ← lintegral_indicator (hneg.measurable hs),
    ← lintegral_indicator hs, ← hneg.lintegral_comp (hw.indicator hs)]
  refine lintegral_congr fun x => ?_
  by_cases hx : -x ∈ s
  · simp [hx, w, huaPickrellWeight_neg]
  · simp [hx]

theorem map_neg_huaPickrellLaw (N : ℕ) (β τ : ℝ) :
    Measure.map (fun x : Tuple N => -x) (huaPickrellLaw N β (τ : ℂ)) =
      huaPickrellLaw N β (τ : ℂ) := by
  change Measure.map Neg.neg (normalize (rawHuaPickrellLaw N β (τ : ℂ))) =
    normalize (rawHuaPickrellLaw N β (τ : ℂ))
  rw [map_normalize measurable_neg, map_neg_rawHuaPickrellLaw]

private theorem trace_neg_eq {N : ℕ} (x : Tuple N) : trace (-x) = -trace x := by
  simp [trace]

theorem map_neg_huaPickrellTraceLaw (N : ℕ) (β τ : ℝ) :
    Measure.map (fun x : ℝ => -x) (Measure.map trace (huaPickrellLaw N β (τ : ℂ))) =
      Measure.map trace (huaPickrellLaw N β (τ : ℂ)) := by
  have ht : Measurable (@trace N) := by
    unfold trace
    fun_prop
  rw [Measure.map_map measurable_neg ht]
  calc
    _ = Measure.map trace (Measure.map (fun x : Tuple N => -x) (huaPickrellLaw N β (τ : ℂ))) := by
      rw [Measure.map_map ht measurable_neg]
      congr 1
      funext x
      exact (trace_neg_eq x).symm
    _ = _ := by rw [map_neg_huaPickrellLaw]

/-- Averaging the trace preserves its reflection symmetry at every finite rank. -/
theorem integral_neg_average_huaPickrellLaw (N : ℕ) (β τ : ℝ) (f : ℝ →ᵇ ℝ) :
    (∫ x, f (-(trace x / N)) ∂huaPickrellLaw N β (τ : ℂ)) =
      ∫ x, f (trace x / N) ∂huaPickrellLaw N β (τ : ℂ) := by
  let g := fun x : Tuple N => f (trace x / N)
  have hg : Measurable g := f.continuous.measurable.comp (by unfold trace; fun_prop)
  have hs := integral_map (μ := huaPickrellLaw N β (τ : ℂ))
    (measurable_neg : Measurable (fun x : Tuple N => -x)).aemeasurable hg.aestronglyMeasurable
  rw [map_neg_huaPickrellLaw] at hs
  simpa only [g, trace_neg_eq, neg_div] using hs.symm

/-- Any weak limit of the averaged finite traces has the same reflection symmetry. -/
theorem map_neg_of_IsHuaPickrellLimit (β τ : ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : IsHuaPickrellLimit β (τ : ℂ) μ) :
    Measure.map (fun x : ℝ => -x) (μ : Measure ℝ) = (μ : Measure ℝ) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_neg.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  let g : ℝ →ᵇ ℝ := f.compContinuous ⟨fun x : ℝ => -x, continuous_neg⟩
  have hneg := hμ g
  change Tendsto (fun N : ℕ =>
    ∫ x, f (-(trace x / N)) ∂huaPickrellLaw N β (τ : ℂ))
    atTop (𝓝 (∫ x, f (-x) ∂(μ : Measure ℝ))) at hneg
  simp_rw [integral_neg_average_huaPickrellLaw] at hneg
  exact tendsto_nhds_unique hneg (hμ f)

end CircJacMoments
