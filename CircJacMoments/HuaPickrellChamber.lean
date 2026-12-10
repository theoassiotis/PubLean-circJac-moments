module

public import CircJacMoments.OrderedTrace
public import OV.EnsembleDensities

/-! The exact weight and trace comparison with the pinned Hua–Pickrell row
type used by the native coherent arrays. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CircJacMoments

noncomputable section

private theorem nativeHuaPickrellWeight_eq {N : ℕ} (β : ℝ) (τ : ℂ) (x : OV.Tuple N) :
    OV.Ensembles.hpWeight β τ x = huaPickrellWeight β τ x.x := by
  have he : -(τ.re + OV.Ensembles.hpShift β N) =
      -τ.re - β * ((N : ℝ) - 1) / 2 - 1 := by
    unfold OV.Ensembles.hpShift
    ring
  simp only [OV.Ensembles.hpWeight, OV.Ensembles.hpOneBody, he,
    OV.Ensembles.vandermondePower, OV.Ensembles.indexPairs, huaPickrellWeight, pairs]
  exact mul_comm _ _

theorem map_nativeHuaPickrellChamber (N : ℕ) (β : ℝ) (τ : ℂ) :
    Measure.map OV.Tuple.x (OV.Ensembles.hpUnnormalized β τ N) =
      weightedLaw (descendingChamber N) (huaPickrellWeight β τ) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf OV.Tuple.measurable_x]
  unfold OV.Ensembles.hpUnnormalized weightedLaw
  have hw := (measurable_huaPickrellWeight (N := N) β τ).ennreal_ofReal
  change (∫⁻ a, (f ∘ OV.Tuple.x) a ∂(OV.Ensembles.chamberVolume N).withDensity
      (fun x => ENNReal.ofReal (OV.Ensembles.hpWeight β τ x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
      (OV.Ensembles.measurable_hpWeight β τ N).ennreal_ofReal (hf.comp OV.Tuple.measurable_x),
    lintegral_withDensity_eq_lintegral_mul _ hw hf]
  simp_rw [nativeHuaPickrellWeight_eq β τ]
  change (∫⁻ a, ((fun x : Fin N → ℝ => ENNReal.ofReal (huaPickrellWeight β τ x)) * f) a.x
      ∂OV.Ensembles.chamberVolume N) = _
  rw [← lintegral_map (hw.mul hf) OV.Tuple.measurable_x, OV.Ensembles.chamberVolume_map_x]
  rfl

theorem map_trace_eq_nativeHuaPickrellChamber (N : ℕ) (β : ℝ) (hβ : 0 < β) (τ : ℂ) :
    Measure.map trace (huaPickrellLaw N β τ) =
      Measure.map (fun row : OV.Tuple N => trace row.x)
        (normalize (OV.Ensembles.hpUnnormalized β τ N)) := by
  rw [map_trace_huaPickrellLaw_eq_descendingChamber hβ, ← map_nativeHuaPickrellChamber,
    ← map_normalize OV.Tuple.measurable_x,
    Measure.map_map measurable_trace OV.Tuple.measurable_x]
  rfl

end

end CircJacMoments
