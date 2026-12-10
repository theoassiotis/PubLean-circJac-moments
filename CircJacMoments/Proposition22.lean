module

public import CircJacMoments.CayleyMeasure
public import CircJacMoments.CayleyMoment
public import CircJacMoments.HuaPickrellIntegrability
public import CircJacMoments.Targets

/-! Proposition 2.2. The tilt and the coordinatewise substitution leave a
factor independent of the derivative exponent. Evaluating at zero gives
the original zero-derivative moment as that factor. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

theorem isProbabilityMeasure_huaPickrellLaw (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {τ : ℂ} (hτ : -(1 / 2 : ℝ) < τ.re) :
    IsProbabilityMeasure (huaPickrellLaw N β τ) :=
  ⟨normalize_univ (rawHuaPickrellLaw N β τ) (rawHuaPickrellLaw_univ_pos N β τ).ne'
    (huaPickrellRaw_mass_lt_top (N := N) hβ hτ).ne⟩

theorem circularJacobiMass_lt_top (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {τ : ℂ}
    (hτ : -(1 / 2 : ℝ) < τ.re) : circularJacobiMass N β τ < ∞ :=
  circularJacobiMass_lt_top_of_rawHuaPickrellLaw_lt_top N β τ
    (huaPickrellRaw_mass_lt_top hβ hτ)

theorem isProbabilityMeasure_circularJacobiLaw (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {δ : ℂ} (hδ : -(1 / 2 : ℝ) < δ.re) :
    IsProbabilityMeasure (circularJacobiLaw N β δ) :=
  ⟨normalize_univ (rawCircularJacobiLaw N β δ) (circularJacobiMass_pos N β δ).ne'
    (circularJacobiMass_lt_top N hβ hδ).ne⟩

private theorem jointObservable_ae_eq_tilt (N : ℕ) (β : ℝ) (δ : ℂ) (s h : ℝ) :
    jointObservable s h =ᵐ[circularJacobiLaw N β δ]
      (fun θ => |realCharacteristic θ 0| ^ (2 * s) *
        ((2 : ℝ) ^ (-2 * h) * absPower (2 * h) (trace (cayleyCoordinates θ)))) := by
  filter_upwards [ae_mem_circleBox_circularJacobiLaw N β δ] with θ hθ
  change jointObservable s h θ = |realCharacteristic θ 0| ^ (2 * s) *
    ((2 : ℝ) ^ (-2 * h) * absPower (2 * h) (trace (fun j => cayleyCoordinate (θ j))))
  simpa only [mul_assoc] using jointObservable_cayley s h θ hθ

theorem measurable_absPower_trace {N : ℕ} (p : ℝ) :
    Measurable (fun x : Tuple N => absPower p (trace x)) := by
  have ht : Measurable (@trace N) := by
    unfold trace
    exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
  exact (continuous_abs.measurable.comp ht).pow_const p

theorem jointMoment_eq_tilted_trace (N : ℕ) (β : ℝ) (δ : ℂ) (s h : ℝ)
    (hfin : circularJacobiMass N β ((s : ℂ) + δ) ≠ ∞) :
    jointMoment N β δ s h =
      ((circularJacobiMass N β δ)⁻¹ * circularJacobiMass N β ((s : ℂ) + δ)).toReal *
        (2 : ℝ) ^ (-2 * h) * huaPickrellMoment N β ((s : ℂ) + δ) (2 * h) := by
  let τ : ℂ := (s : ℂ) + δ
  let g : Tuple N → ℝ := fun θ => (2 : ℝ) ^ (-2 * h) * absPower (2 * h) (trace (cayleyCoordinates θ))
  let d : Tuple N → ℝ≥0∞ := fun θ => ENNReal.ofReal (|realCharacteristic θ 0| ^ (2 * s))
  change (∫ θ, jointObservable s h θ ∂circularJacobiLaw N β δ) = _
  calc
    _ = ∫ θ, |realCharacteristic θ 0| ^ (2 * s) * g θ ∂circularJacobiLaw N β δ :=
      integral_congr_ae (jointObservable_ae_eq_tilt N β δ s h)
    _ = ∫ θ, g θ ∂(circularJacobiLaw N β δ).withDensity d := by
      symm
      rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_abs_realCharacteristic_rpow (2 * s)).ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) g]
      simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _), smul_eq_mul]
    _ = _ := by
      have heq := circularJacobiLaw_tilt N β s δ hfin
      change (circularJacobiLaw N β δ).withDensity d =
        ((circularJacobiMass N β δ)⁻¹ * circularJacobiMass N β τ) •
          circularJacobiLaw N β τ at heq
      have hmap := integral_map (μ := circularJacobiLaw N β τ)
        (measurable_cayleyCoordinates N).aemeasurable
        (measurable_absPower_trace (N := N) (2 * h)).aestronglyMeasurable
      rw [map_circularJacobiLaw_cayley] at hmap
      rw [heq, integral_smul_measure, smul_eq_mul]
      simp only [g, integral_const_mul, ← hmap, huaPickrellMoment, mul_assoc]
      rfl

theorem integrable_jointObservable (N : ℕ) (β : ℝ) (δ : ℂ) (s h : ℝ)
    (hfin : circularJacobiMass N β ((s : ℂ) + δ) < ∞)
    (htrace : Integrable (fun x => absPower (2 * h) (trace x))
      (huaPickrellLaw N β ((s : ℂ) + δ))) :
    Integrable (jointObservable s h) (circularJacobiLaw N β δ) := by
  let τ : ℂ := (s : ℂ) + δ
  let g : Tuple N → ℝ := fun θ => (2 : ℝ) ^ (-2 * h) * absPower (2 * h) (trace (cayleyCoordinates θ))
  let d : Tuple N → ℝ≥0∞ := fun θ => ENNReal.ofReal (|realCharacteristic θ 0| ^ (2 * s))
  have hf : MeasurePreserving (@cayleyCoordinates N)
      (circularJacobiLaw N β τ) (huaPickrellLaw N β τ) :=
    ⟨measurable_cayleyCoordinates N, map_circularJacobiLaw_cayley N β τ⟩
  have hg : Integrable g (circularJacobiLaw N β τ) :=
    (hf.integrable_comp_of_integrable htrace).const_mul _
  have htilt : Integrable g ((circularJacobiLaw N β δ).withDensity d) := by
    change Integrable g ((circularJacobiLaw N β δ).withDensity
      (fun θ => ENNReal.ofReal (|realCharacteristic θ 0| ^ (2 * s))))
    rw [circularJacobiLaw_tilt N β s δ hfin.ne]
    exact hg.smul_measure (ENNReal.mul_lt_top
      (ENNReal.inv_ne_top.mpr (circularJacobiMass_pos N β δ).ne').lt_top hfin).ne
  have hi := (integrable_withDensity_iff_integrable_smul'
    (measurable_abs_realCharacteristic_rpow (2 * s)).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp htilt
  refine (integrable_congr (jointObservable_ae_eq_tilt N β δ s h)).mpr ?_
  simpa only [d, g, ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _), smul_eq_mul] using hi

theorem jointMoment_zero_eq_mass_ratio (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (δ : ℂ) (s : ℝ)
    (hτ : -(1 / 2 : ℝ) < ((s : ℂ) + δ).re) :
    jointMoment N β δ s 0 =
      (circularJacobiMass N β ((s : ℂ) + δ)).toReal / (circularJacobiMass N β δ).toReal := by
  let _ := isProbabilityMeasure_huaPickrellLaw N hβ hτ
  rw [jointMoment_eq_tilted_trace N β δ s 0 (circularJacobiMass_lt_top N hβ hτ).ne]
  simp [huaPickrellMoment, absPower, ENNReal.toReal_mul, div_eq_mul_inv, mul_comm]

/-- The finite-N identity and integrability in Proposition 2.2. -/
theorem proposition2_2 : Proposition2_2 := by
  intro N β δ s h hN hβ _ hτ hhlo hhhi
  have hτ' : -(1 / 2 : ℝ) < ((s : ℂ) + δ).re := by simpa using hτ
  have hp' : 2 * h < 2 * ((s : ℂ) + δ).re + 1 := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hi := integrable_absPower_trace_huaPickrellLaw hN hβ.le hτ' (by linarith) hp'
  have hfin := circularJacobiMass_lt_top N hβ.le hτ'
  refine ⟨integrable_jointObservable N β δ s h hfin hi, hi, ?_⟩
  rw [jointMoment_eq_tilted_trace N β δ s h hfin.ne,
    jointMoment_zero_eq_mass_ratio N hβ.le δ s hτ']
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv,
    mul_comm (circularJacobiMass N β δ).toReal⁻¹]

end

end CircJacMoments
