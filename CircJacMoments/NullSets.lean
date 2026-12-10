module

public import CircJacMoments.CayleyMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The endpoints of the angular box and the zero of the trace are null sets.
This identifies the ordinary negative moments with the corresponding
totalised real powers used in the Lean integrals. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CircJacMoments

theorem restrict_closedAngleBox_eq (N : ℕ) :
    (volume : Measure (Tuple N)).restrict {θ | ∀ j, θ j ∈ Icc 0 (2 * Real.pi)} =
      volume.restrict (circleBox N) := by
  apply Measure.restrict_congr_set
  have h (j : Fin N) (t : ℝ) : ∀ᵐ θ : Tuple N ∂volume, θ j ≠ t := by
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) j t
  have hall : ∀ᵐ θ : Tuple N ∂volume, ∀ j, θ j ≠ 0 ∧ θ j ≠ 2 * Real.pi :=
    ae_all_iff.mpr fun j => (h j 0).and (h j (2 * Real.pi))
  filter_upwards [hall] with θ hθ
  apply propext
  change (∀ j, θ j ∈ Icc 0 (2 * Real.pi)) ↔ (∀ j, θ j ∈ Ioo 0 (2 * Real.pi))
  constructor
  · intro hclosed j
    exact ⟨lt_of_le_of_ne (hclosed j).1 (hθ j).1.symm,
      lt_of_le_of_ne (hclosed j).2 (hθ j).2⟩
  · intro hopen j
    exact ⟨(hopen j).1.le, (hopen j).2.le⟩

theorem volume_trace_zero {N : ℕ} (hN : 0 < N) :
    (volume : Measure (Tuple N)) {x | trace x = 0} = 0 := by
  let f : Tuple N →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have hf (x : Tuple N) : f x = trace x := by
    simp [f, trace, LinearMap.sum_apply]
  have hproper : LinearMap.ker f ≠ ⊤ := by
    intro h
    have hz : f (fun _ => 1) = 0 := LinearMap.mem_ker.mp (by simp [h])
    have hcast : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    exact hcast (by simpa [hf, trace] using hz)
  have hset : {x : Tuple N | trace x = 0} = (LinearMap.ker f : Set (Tuple N)) := by
    ext x
    simp [LinearMap.mem_ker, hf]
  rw [hset]
  exact Measure.addHaar_submodule volume _ hproper

theorem ae_trace_ne_zero_huaPickrellLaw {N : ℕ} (hN : 0 < N) (β : ℝ) (τ : ℂ) :
    ∀ᵐ x ∂huaPickrellLaw N β τ, trace x ≠ 0 := by
  apply Measure.ae_smul_measure
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [Measure.restrict_univ]
  exact compl_mem_ae_iff.mpr (volume_trace_zero hN)

theorem ae_deriv_realCharacteristic_ne_zero_circularJacobiLaw {N : ℕ} (hN : 0 < N)
    (β : ℝ) (δ : ℂ) :
    ∀ᵐ θ ∂circularJacobiLaw N β δ, deriv (realCharacteristic θ) 0 ≠ 0 := by
  have htrace := ae_trace_ne_zero_huaPickrellLaw hN β δ
  rw [← map_circularJacobiLaw_cayley] at htrace
  have htrace' := ae_of_ae_map (measurable_cayleyCoordinates N).aemeasurable htrace
  filter_upwards [htrace', ae_mem_circleBox_circularJacobiLaw N β δ] with θ hθ hbox
  intro hz
  have hlog := realCharacteristic_logDerivative θ hbox
  change deriv (realCharacteristic θ) 0 / realCharacteristic θ 0 =
    trace (cayleyCoordinates θ) / 2 at hlog
  rw [hz, zero_div] at hlog
  exact hθ ((div_eq_zero_iff.mp hlog.symm).resolve_right (by norm_num))

end CircJacMoments
