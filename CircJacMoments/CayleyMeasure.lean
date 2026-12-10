module

public import CircJacMoments.CayleyTransport
public import CircJacMoments.CayleyWeights
public import CircJacMoments.EnsembleMeasures

/-! Raw density transport and the tilt of the finite Circular Jacobi law. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

def cayleyDensityFactor (N : ℕ) (β : ℝ) (τ : ℂ) : ℝ :=
  (2 : ℝ) ^ ((N : ℝ) + β * N * ((N : ℝ) - 1) / 2 + 2 * N * τ.re)

theorem cayleyDensityFactor_pos (N : ℕ) (β : ℝ) (τ : ℂ) :
    0 < cayleyDensityFactor N β τ :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem map_rawCircularJacobiLaw_cayley (N : ℕ) (β : ℝ) (τ : ℂ) :
    Measure.map cayleyCoordinates (rawCircularJacobiLaw N β τ) =
      ENNReal.ofReal (cayleyDensityFactor N β τ) • rawHuaPickrellLaw N β τ := by
  apply map_cayleyCoordinates_weightedLaw _ _ _ (cayleyDensityFactor_pos N β τ).le
  intro x
  rw [mul_comm]
  exact circularJacobiWeight_cayley β τ x

theorem circularJacobiMass_eq_cayley (N : ℕ) (β : ℝ) (τ : ℂ) :
    circularJacobiMass N β τ =
      ENNReal.ofReal (cayleyDensityFactor N β τ) * rawHuaPickrellLaw N β τ univ := by
  have h := congrArg (fun m : Measure (Tuple N) => m univ)
    (map_rawCircularJacobiLaw_cayley N β τ)
  simpa only [Measure.map_apply (measurable_cayleyCoordinates N) MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, smul_eq_mul, circularJacobiMass] using h

theorem circularJacobiMass_pos (N : ℕ) (β : ℝ) (τ : ℂ) :
    0 < circularJacobiMass N β τ := by
  rw [circularJacobiMass_eq_cayley]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (cayleyDensityFactor_pos N β τ)).ne'
    (rawHuaPickrellLaw_univ_pos N β τ).ne')

theorem circularJacobiMass_lt_top_of_rawHuaPickrellLaw_lt_top (N : ℕ) (β : ℝ) (τ : ℂ)
    (hfin : rawHuaPickrellLaw N β τ univ < ∞) :
    circularJacobiMass N β τ < ∞ := by
  rw [circularJacobiMass_eq_cayley]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

theorem map_circularJacobiLaw_cayley (N : ℕ) (β : ℝ) (τ : ℂ) :
    Measure.map cayleyCoordinates (circularJacobiLaw N β τ) = huaPickrellLaw N β τ := by
  change Measure.map cayleyCoordinates (normalize (rawCircularJacobiLaw N β τ)) =
    normalize (rawHuaPickrellLaw N β τ)
  rw [map_normalize (measurable_cayleyCoordinates N), map_rawCircularJacobiLaw_cayley,
    normalize_smul _ _ (ENNReal.ofReal_pos.mpr (cayleyDensityFactor_pos N β τ)).ne'
      ENNReal.ofReal_ne_top]

theorem rawCircularJacobiLaw_tilt (N : ℕ) (β s : ℝ) (δ : ℂ) :
    (rawCircularJacobiLaw N β δ).withDensity
      (fun θ => ENNReal.ofReal (|realCharacteristic θ 0| ^ (2 * s))) =
      rawCircularJacobiLaw N β ((s : ℂ) + δ) := by
  unfold rawCircularJacobiLaw weightedLaw
  rw [← withDensity_mul _ (measurable_circularJacobiWeight β δ).ennreal_ofReal
    (measurable_abs_realCharacteristic_rpow (2 * s)).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_circleBox N)] with θ hθ
  change ENNReal.ofReal (circularJacobiWeight β δ θ) *
    ENNReal.ofReal (|realCharacteristic θ 0| ^ (2 * s)) =
      ENNReal.ofReal (circularJacobiWeight β ((s : ℂ) + δ) θ)
  rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg (abs_nonneg _) _), mul_comm,
    circularJacobiWeight_tilt β s δ θ hθ]

theorem circularJacobiLaw_tilt (N : ℕ) (β s : ℝ) (δ : ℂ)
    (hfin : circularJacobiMass N β ((s : ℂ) + δ) ≠ ∞) :
    (circularJacobiLaw N β δ).withDensity
      (fun θ => ENNReal.ofReal (|realCharacteristic θ 0| ^ (2 * s))) =
      ((circularJacobiMass N β δ)⁻¹ * circularJacobiMass N β ((s : ℂ) + δ)) •
        circularJacobiLaw N β ((s : ℂ) + δ) := by
  let τ : ℂ := (s : ℂ) + δ
  change ((circularJacobiMass N β δ)⁻¹ • rawCircularJacobiLaw N β δ).withDensity
    (fun θ => ENNReal.ofReal (|realCharacteristic θ 0| ^ (2 * s))) =
      ((circularJacobiMass N β δ)⁻¹ * circularJacobiMass N β τ) •
        normalize (rawCircularJacobiLaw N β τ)
  have hscaled :
      circularJacobiMass N β τ • normalize (rawCircularJacobiLaw N β τ) =
        rawCircularJacobiLaw N β τ :=
    smul_normalize _ (circularJacobiMass_pos N β τ).ne' hfin
  rw [withDensity_smul_measure, rawCircularJacobiLaw_tilt, ← smul_smul, hscaled]

theorem ae_mem_circleBox_circularJacobiLaw (N : ℕ) (β : ℝ) (δ : ℂ) :
    ∀ᵐ θ ∂(circularJacobiLaw N β δ), θ ∈ circleBox N := by
  apply Measure.ae_smul_measure
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_circleBox N))

end

end CircJacMoments
