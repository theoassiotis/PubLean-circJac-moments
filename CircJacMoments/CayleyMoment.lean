module

public import CircJacMoments.Cayley
public import CircJacMoments.Ensembles

/-! The observable identity used before changing variables in Proposition 2.2. -/

@[expose] public section

namespace CircJacMoments

theorem jointObservable_cayley {N : ℕ} (s h : ℝ) (θ : Tuple N) (hθ : θ ∈ circleBox N) :
    jointObservable s h θ =
      |realCharacteristic θ 0| ^ (2 * s) * (2 : ℝ) ^ (-2 * h) *
        absPower (2 * h) (trace (fun j => cayleyCoordinate (θ j))) := by
  have hΨ := realCharacteristic_zero_ne_zero θ hθ
  have hderiv := (div_eq_iff hΨ).mp (realCharacteristic_logDerivative θ hθ)
  rw [mul_comm] at hderiv
  have hpositive := abs_pos.mpr hΨ
  have hscale : |realCharacteristic θ 0| ^ (2 * s - 2 * h) *
      |realCharacteristic θ 0| ^ (2 * h) = |realCharacteristic θ 0| ^ (2 * s) := by
    rw [← Real.rpow_add hpositive]
    congr 1
    ring
  rw [jointObservable, absPower, hderiv, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), Real.div_rpow (abs_nonneg _) (by norm_num),
    show -2 * h = -(2 * h) by ring, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_eq_mul_inv]
  rw [← hscale]
  ring

end CircJacMoments
