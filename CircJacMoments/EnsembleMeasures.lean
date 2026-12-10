module

public import CircJacMoments.Ensembles
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity

/-! Measurability, positive mass, and normalisation for the finite ensemble densities. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

abbrev rawCircularJacobiLaw (N : ℕ) (β : ℝ) (δ : ℂ) : Measure (Tuple N) :=
  weightedLaw (circleBox N) (circularJacobiWeight β δ)

abbrev rawHuaPickrellLaw (N : ℕ) (β : ℝ) (τ : ℂ) : Measure (Tuple N) :=
  weightedLaw Set.univ (huaPickrellWeight (N := N) β τ)

theorem measurable_circularJacobiWeight {N : ℕ} (β : ℝ) (δ : ℂ) :
    Measurable (circularJacobiWeight (N := N) β δ) := by
  unfold circularJacobiWeight anglePoint
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro p _
    fun_prop
  · apply Finset.measurable_prod
    intro j _
    fun_prop

theorem measurable_huaPickrellWeight {N : ℕ} (β : ℝ) (τ : ℂ) :
    Measurable (huaPickrellWeight (N := N) β τ) := by
  unfold huaPickrellWeight
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro p _
    fun_prop
  · apply Finset.measurable_prod
    intro j _
    fun_prop

theorem measurable_abs_realCharacteristic_rpow {N : ℕ} (s : ℝ) :
    Measurable (fun θ : Tuple N => |realCharacteristic θ 0| ^ s) := by
  have hf : Measurable (fun θ : Tuple N => realCharacteristic θ 0) := by
    unfold realCharacteristic
    apply Finset.measurable_prod
    intro j _
    fun_prop
  exact (continuous_abs.measurable.comp hf).pow_const s

theorem rawHuaPickrellLaw_univ_pos (N : ℕ) (β : ℝ) (τ : ℂ) :
    0 < rawHuaPickrellLaw N β τ univ := by
  let U : Set (Tuple N) := ⋂ p : ↥(pairs N), {x | x p.1.1 ≠ x p.1.2}
  have hU : IsOpen U := isOpen_iInter_of_finite fun p =>
    isOpen_ne_fun (continuous_apply p.1.1) (continuous_apply p.1.2)
  have hne : U.Nonempty := by
    refine ⟨fun i => (i.val : ℝ), mem_iInter.2 fun p => ?_⟩
    change (p.1.1.val : ℝ) ≠ (p.1.2.val : ℝ)
    exact ne_of_lt (by exact_mod_cast (show p.1.1.val < p.1.2.val from
      (Finset.mem_filter.mp p.2).2))
  change 0 < weightedLaw univ (huaPickrellWeight (N := N) β τ) univ
  rw [weightedLaw, Measure.restrict_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_pos_iff_support
      (measurable_huaPickrellWeight β τ).ennreal_ofReal]
  refine (hU.measure_pos volume hne).trans_le (measure_mono fun x hx => ?_)
  apply Function.mem_support.mpr
  apply (ENNReal.ofReal_pos.mpr ?_).ne'
  unfold huaPickrellWeight
  refine mul_pos (Finset.prod_pos fun p hp => ?_) (Finset.prod_pos fun j _ => ?_)
  · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (mem_iInter.mp hx ⟨p, hp⟩))) _
  · exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem normalize_univ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h0 : μ univ ≠ 0) (hfin : μ univ ≠ ∞) : normalize μ univ = 1 := by
  rw [normalize, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 hfin]

theorem smul_normalize {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h0 : μ univ ≠ 0) (hfin : μ univ ≠ ∞) : μ univ • normalize μ = μ := by
  rw [normalize, smul_smul, ENNReal.mul_inv_cancel h0 hfin, one_smul]

theorem normalize_smul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℝ≥0∞) (h0 : c ≠ 0) (hfin : c ≠ ∞) :
    normalize (c • μ) = normalize μ := by
  simp only [normalize, Measure.smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl h0) (Or.inl hfin)]
  rw [mul_comm c⁻¹, mul_assoc, ENNReal.inv_mul_cancel h0 hfin, mul_one]

theorem map_normalize {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {f : α → γ} (hf : Measurable f) (μ : Measure α) :
    Measure.map f (normalize μ) = normalize (Measure.map f μ) := by
  simp only [normalize, Measure.map_smul _ hf.aemeasurable,
    Measure.map_apply hf MeasurableSet.univ, preimage_univ]

end

end CircJacMoments
