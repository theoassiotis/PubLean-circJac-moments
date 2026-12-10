module

public import CircJacMoments.HuaPickrellChamber
public import CircJacMoments.Targets
public import CircJacMoments.TraceConvergence
public import OrbitalBetaRandomEntire.EnsembleApplicationAdapter
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The coherent Hua–Pickrell arrays and the trace limit of Section 3. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace CircJacMoments

noncomputable section

open OrbitalBetaRandomEntire

theorem measurable_nativeRowSum {N : ℕ} : Measurable (@OV.Tuple.sum N) :=
  measurable_trace.comp OV.Tuple.measurable_x

/-- The finite labelled trace law agrees with the trace law of the coherent row. -/
theorem map_trace_eq_nativeHuaPickrellRow (N : ℕ) (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) :
    Measure.map trace (huaPickrellLaw N β τ.value) =
      Measure.map OV.Tuple.sum
        (OV.Orbital.rowLaw (nativeHuaPickrellArrayLaw β hβ τ) N : Measure (OV.Tuple N)) := by
  rw [map_trace_eq_nativeHuaPickrellChamber N β hβ, nativeHuaPickrellArrayLaw_rowMeasure]
  rfl

theorem map_nativeHuaPickrell_rowSum (N : ℕ) (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) :
    Measure.map (fun a : OV.InterlacingArray => (a.row N).sum)
      (nativeHuaPickrellArrayLaw β hβ τ : Measure OV.InterlacingArray) =
      Measure.map trace (huaPickrellLaw N β τ.value) := by
  rw [map_trace_eq_nativeHuaPickrellRow N β hβ τ, OV.Orbital.rowLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_nativeRowSum (OV.InterlacingArray.measurable_row N)]
  rfl

/-- The boundary's first coordinate is the a.s. limit of the averaged traces. -/
theorem ae_nativeHuaPickrell_trace_tendsto (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) :
    ∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ τ : Measure OV.InterlacingArray),
      Tendsto (fun N : ℕ => (a.row N).sum / (N : ℝ)) atTop
        (𝓝 (nativeArrayBoundary a).gamma1) :=
  (nativeHuaPickrell_ae_conditions β hβ τ).mono fun a ha =>
    ((OV.InterlacingArray.normalized_conditions_iff a _).mp ha).2.2.1

def huaPickrellTraceLimitLaw (β : ℝ) (hβ : 0 < β) (τ : OV.Ensembles.HPParameter) :
    ProbabilityMeasure ℝ :=
  (nativeHuaPickrellArrayLaw β hβ τ).map (fun a => (nativeArrayBoundary a).gamma1)

theorem integral_huaPickrell_averagedTrace_eq_native {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (trace x / (N : ℝ)) ∂huaPickrellLaw N β τ.value) =
      ∫ a : OV.InterlacingArray, g ((a.row N).sum / (N : ℝ))
        ∂(nativeHuaPickrellArrayLaw β hβ τ : Measure OV.InterlacingArray) := by
  let k : ℝ → ℝ := fun v => g (v / (N : ℝ))
  have hk : Measurable k := hg.comp (measurable_id.div_const _)
  have hm := measurable_nativeRowSum.comp (OV.InterlacingArray.measurable_row N)
  calc
    _ = ∫ v, k v ∂Measure.map trace (huaPickrellLaw N β τ.value) :=
      (integral_map measurable_trace.aemeasurable hk.aestronglyMeasurable).symm
    _ = ∫ v, k v ∂Measure.map (fun a : OV.InterlacingArray => (a.row N).sum)
        (nativeHuaPickrellArrayLaw β hβ τ : Measure OV.InterlacingArray) := by
      rw [map_nativeHuaPickrell_rowSum N β hβ τ]
    _ = _ := integral_map hm.aemeasurable hk.aestronglyMeasurable

/-- The O–V trace limit realises the weak limit law on the full coherence domain. -/
theorem isHuaPickrellLimit_huaPickrellTraceLimitLaw (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) :
    IsHuaPickrellLimit β τ.value (huaPickrellTraceLimitLaw β hβ τ) := by
  intro g
  let ν := nativeHuaPickrellArrayLaw β hβ τ
  let X : OV.InterlacingArray → ℝ := fun a => (nativeArrayBoundary a).gamma1
  have hX : Measurable X :=
    OV.Parameters.continuous_gamma1.measurable.comp measurable_nativeArrayBoundary
  change Tendsto
    (fun N => ∫ x, g (trace x / (N : ℝ)) ∂huaPickrellLaw N β τ.value)
    atTop (𝓝 (∫ x, g x ∂Measure.map X (ν : Measure OV.InterlacingArray)))
  simp_rw [integral_huaPickrell_averagedTrace_eq_native β hβ τ g.continuous.measurable]
  rw [integral_map hX.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_filter_of_norm_le_const
  · refine Filter.Eventually.of_forall fun n => ?_
    have hm := measurable_nativeRowSum.comp (OV.InterlacingArray.measurable_row n)
    exact (g.continuous.measurable.comp (hm.div_const (n : ℝ))).aestronglyMeasurable
  · exact ⟨‖g‖, Filter.Eventually.of_forall fun n =>
      ae_of_all _ fun a => BoundedContinuousFunction.norm_coe_le_norm g _⟩
  · filter_upwards [ae_nativeHuaPickrell_trace_tendsto β hβ τ] with a ha
    exact (g.continuous.continuousAt.tendsto.comp ha)

theorem existsUnique_huaPickrellLimit (β : ℝ) (hβ : 0 < β) (τ : ℂ)
    (hτ : -(1 / 2 : ℝ) < τ.re) : ∃! μ, IsHuaPickrellLimit β τ μ := by
  let σ : OV.Ensembles.HPParameter := ⟨τ, hτ⟩
  have hlim := isHuaPickrellLimit_huaPickrellTraceLimitLaw β hβ σ
  exact ⟨huaPickrellTraceLimitLaw β hβ σ, hlim, fun _ hμ => isTraceLimitLaw_unique hμ hlim⟩

end

end CircJacMoments
