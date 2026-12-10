module

public import CircJacMoments.ForresterScalarFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Removing terms whose upper-half-plane pole has cancelled. -/

@[expose] public section

open Complex MeasureTheory
open scoped BigOperators

namespace CircJacMoments

private theorem norm_one_sub_ofReal_mul_I_sq (x : ℝ) :
    ‖1 - (x : ℂ) * I‖ ^ 2 = 1 + x ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp [mul_re, mul_im, pow_two]

private theorem integrable_exp_mul_lowerCauchyPower {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    Integrable (fun x : ℝ => exp ((t * x : ℝ) * I) * ((1 - (x : ℂ) * I) ^ d)⁻¹) := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have hS := norm_one_sub_ofReal_mul_I_sq x
  have hb : 1 ≤ ‖1 - (x : ℂ) * I‖ := by
    nlinarith [sq_nonneg x, norm_nonneg (1 - (x : ℂ) * I)]
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_inv, norm_pow, ← hS]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hb hd)

/-- If multiplication by the indicated power has cancelled the upper pole,
the remaining rational integrand has zero Fourier transform at positive frequency. -/
theorem integral_exp_mul_cancelledCauchyPole_eq_zero {n d : ℕ} (hd : n + 2 ≤ d)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, exp ((t * x : ℝ) * I) * (1 + (x : ℂ) * I) ^ n *
      ((1 - (x : ℂ) * I) ^ d)⁻¹) = 0 := by
  let C (k : ℕ) : ℂ := (-1 : ℂ) ^ k * 2 ^ (n - k) * (n.choose k : ℂ)
  let f (k : ℕ) (x : ℝ) := C k * (exp ((t * x : ℝ) * I) * ((1 - (x : ℂ) * I) ^ (d - k))⁻¹)
  have hsplit (x : ℝ) : exp ((t * x : ℝ) * I) * (1 + (x : ℂ) * I) ^ n *
        ((1 - (x : ℂ) * I) ^ d)⁻¹ = ∑ k ∈ Finset.range (n + 1), f k x := by
    let b : ℂ := 1 - (x : ℂ) * I
    have hb : b ≠ 0 := by
      intro he
      have hre := congrArg Complex.re he
      simp [b, mul_re] at hre
    change exp ((t * x : ℝ) * I) * (1 + (x : ℂ) * I) ^ n * (b ^ d)⁻¹ = _
    rw [show 1 + (x : ℂ) * I = -b + 2 by dsimp [b]; ring, add_pow,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simpa using hk
    have hkd : k ≤ d := hkn.trans (by omega)
    rw [neg_pow]
    dsimp only [f, C]
    change exp ((t * x : ℝ) * I) * ((-1 : ℂ) ^ k * b ^ k * 2 ^ (n - k) * ↑(n.choose k)) *
      (b ^ d)⁻¹ = _ * (exp ((t * x : ℝ) * I) * (b ^ (d - k))⁻¹)
    have hd' : b ^ d = b ^ k * b ^ (d - k) := by rw [← pow_add]; congr 1; omega
    rw [hd']
    field_simp [hb]
  simp_rw [hsplit]
  have hIntegrable (k : ℕ) (hk : k ∈ Finset.range (n + 1)) : Integrable (f k) := by
    have hkn : k ≤ n := by simpa using hk
    exact (integrable_exp_mul_lowerCauchyPower (show 2 ≤ d - k by omega) t).const_mul (C k)
  rw [integral_finsetSum _ hIntegrable]
  apply Finset.sum_eq_zero
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have hp : 0 < d - k - 1 := by omega
  have hz := integral_exp_mul_lowerCauchyFactor_eq_zero (q := d - k - 1) hp ht
  rw [show d - k - 1 + 1 = d - k by omega] at hz
  change (∫ x, C k * (exp ((t * x : ℝ) * I) * ((1 - (x : ℂ) * I) ^ (d - k))⁻¹)) = 0
  rw [integral_const_mul, hz, mul_zero]

end CircJacMoments
