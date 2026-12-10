module

public import CircJacMoments.GammaLaplace
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Scalar Fourier kernels for the positive-frequency Cauchy integral in
Forrester v1, Proposition 2.3. A Gamma convolution gives the same
one-variable transform as the residue calculation. -/

@[expose] public section

open Complex MeasureTheory Set
open scoped BigOperators Convolution FourierTransform

namespace CircJacMoments

private noncomputable def gammaKernel (p : ℕ) (x : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun y => (y : ℂ) ^ p * exp (-y) / (p.factorial : ℂ)) x

private theorem integrable_gammaKernel (p : ℕ) : Integrable (gammaKernel p) := by
  rw [show gammaKernel p = (Ioi (0 : ℝ)).indicator
      (fun x : ℝ => (x : ℂ) ^ p * exp (-x) / (p.factorial : ℂ)) from rfl,
    integrable_indicator_iff measurableSet_Ioi]
  have h := Complex.GammaIntegral_convergent
    (s := (p : ℂ) + 1) (by simp; positivity)
  have hi : IntegrableOn (fun x : ℝ => (x : ℂ) ^ p * exp (-x)) (Ioi 0) := by
    simpa [Complex.cpow_natCast, mul_comm] using h
  exact hi.div_const _

private theorem continuous_gammaKernel {p : ℕ} (hp : 0 < p) : Continuous (gammaKernel p) := by
  have h : gammaKernel p = fun x : ℝ => ((max x 0 : ℝ) : ℂ) ^ p * exp (-x) /
      (p.factorial : ℂ) := by
    funext x
    by_cases hx : 0 < x
    · simp [gammaKernel, hx, max_eq_left hx.le]
    · simp [gammaKernel, hx, max_eq_right (le_of_not_gt hx), zero_pow hp.ne']
  rw [h]
  fun_prop

private theorem norm_gammaKernel_le_one (p : ℕ) (x : ℝ) : ‖gammaKernel p x‖ ≤ 1 := by
  by_cases hx : 0 < x
  · have h := Real.pow_div_factorial_le_exp x hx.le p
    rw [gammaKernel, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), norm_div, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, norm_exp, neg_re,
      ofReal_re, norm_natCast, Real.exp_neg]
    have hexp := Real.exp_pos x
    calc
      x ^ p * (Real.exp x)⁻¹ / (p.factorial : ℝ) =
          (x ^ p / (p.factorial : ℝ)) * (Real.exp x)⁻¹ := by ring
      _ ≤ Real.exp x * (Real.exp x)⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hexp.le)
      _ = 1 := mul_inv_cancel₀ hexp.ne'
  · simp [gammaKernel, hx]

private theorem integral_gammaMonomial (p : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ p * exp (-(z * x))) = (z ^ (p + 1))⁻¹ * (p.factorial : ℂ) := by
  have ha : 0 < ((p : ℂ) + 1).re := by simp; positivity
  have hcast : z ^ ((p : ℂ) + 1) = z ^ (p + 1) := by
    simpa only [Nat.cast_succ] using cpow_natCast z (p + 1)
  simpa only [add_sub_cancel_right, cpow_natCast, cpow_neg, hcast, Complex.Gamma_nat_eq_factorial]
    using integral_cpow_mul_exp_neg_mul_Ioi_complexRate ha hz

private theorem fourier_gammaKernel (p : ℕ) (w : ℝ) :
    𝓕 (gammaKernel p) w = ((1 + (2 * (Real.pi : ℂ) * w) * I) ^ (p + 1))⁻¹ := by
  let z : ℂ := 1 + (2 * (Real.pi : ℂ) * w) * I
  have hz : 0 < z.re := by simp [z, mul_re, mul_im]
  have h := integral_gammaMonomial p hz
  rw [Real.fourier_eq']
  change (∫ x : ℝ, _ • gammaKernel p x) = (z ^ (p + 1))⁻¹
  calc
    _ = ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ p * exp (-(z * x)) / (p.factorial : ℂ) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : 0 < x
      · simp only [gammaKernel, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), smul_eq_mul, real_inner_comm,
          Real.inner_apply, ofReal_mul, ofReal_neg, ofReal_ofNat]
        have he : exp (-2 * (Real.pi : ℂ) * ((w : ℂ) * x) * I) * exp (-x) =
            exp (-(z * x)) := by
          rw [← exp_add]
          congr 1
          dsimp [z]
          ring
        rw [mul_div_assoc, mul_left_comm, ← mul_div_assoc, he, ← mul_div_assoc]
      · simp [gammaKernel, hx]
    _ = (z ^ (p + 1))⁻¹ := by
      rw [integral_div, h, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]

private theorem integrable_cauchyFourierProduct (p q : ℕ) :
    Integrable (fun w : ℝ => ((1 + (2 * (Real.pi : ℂ) * w) * I) ^ (p + 1))⁻¹ *
      ((1 - (2 * (Real.pi : ℂ) * w) * I) ^ (q + 1))⁻¹) := by
  refine (integrable_inv_one_add_mul_sq (b := 2 * Real.pi) (by positivity)).mono' (by fun_prop) ?_
  refine ae_of_all _ fun w => ?_
  let x : ℝ := 2 * Real.pi * w
  have hp : ‖1 + (x : ℂ) * I‖ ^ 2 = 1 + x ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [mul_re, mul_im, pow_two]
  have hq : ‖1 - (x : ℂ) * I‖ ^ 2 = 1 + x ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [mul_re, mul_im, pow_two]
  have hplus : 1 ≤ ‖1 + (x : ℂ) * I‖ := by nlinarith [sq_nonneg x, norm_nonneg (1 + (x : ℂ) * I)]
  have hminus : 1 ≤ ‖1 - (x : ℂ) * I‖ := by nlinarith [sq_nonneg x, norm_nonneg (1 - (x : ℂ) * I)]
  have hnorm : ‖1 + (x : ℂ) * I‖ = ‖1 - (x : ℂ) * I‖ := by
    nlinarith [sq_nonneg (‖1 + (x : ℂ) * I‖ - ‖1 - (x : ℂ) * I‖)]
  simp only [← ofReal_ofNat (n := 2), ← ofReal_mul]
  change ‖((1 + (x : ℂ) * I) ^ (p + 1))⁻¹ * ((1 - (x : ℂ) * I) ^ (q + 1))⁻¹‖ ≤
    (1 + x ^ 2)⁻¹
  rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, ← mul_inv, ← hp, ← hnorm, ← pow_add]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hplus (by omega))

private theorem fourier_gammaKernel_neg (p : ℕ) (w : ℝ) :
    𝓕 (fun x : ℝ => gammaKernel p (-x)) w =
      ((1 - (2 * (Real.pi : ℂ) * w) * I) ^ (p + 1))⁻¹ := by
  rw [← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg, fourier_gammaKernel]
  push_cast
  ring_nf

private theorem fourierInv_cauchyFourierProduct (p : ℕ) {q : ℕ} (hq : 0 < q) (t : ℝ) :
    𝓕⁻ (fun w : ℝ => ((1 + (2 * (Real.pi : ℂ) * w) * I) ^ (p + 1))⁻¹ *
      ((1 - (2 * (Real.pi : ℂ) * w) * I) ^ (q + 1))⁻¹) t =
      ∫ x : ℝ, gammaKernel p x * gammaKernel q (x - t) := by
  let g (x : ℝ) := gammaKernel q (-x)
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let f := gammaKernel p ⋆[B] g
  have h₁ := integrable_gammaKernel p
  have h₂ : Integrable g := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
    (integrable_gammaKernel q)
  have hc : Continuous f := by
    have hb : BddAbove (range fun x => ‖g x‖) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact norm_gammaKernel_le_one q (-x)⟩
    exact hb.continuous_convolution_right_of_integrable B h₁
      ((continuous_gammaKernel hq).comp continuous_neg)
  have hF : 𝓕 f = fun w : ℝ => ((1 + (2 * (Real.pi : ℂ) * w) * I) ^ (p + 1))⁻¹ *
      ((1 - (2 * (Real.pi : ℂ) * w) * I) ^ (q + 1))⁻¹ := by
    funext w
    rw [show f = gammaKernel p ⋆[ContinuousLinearMap.mul ℂ ℂ] g from rfl,
      Real.fourier_mul_convolution_eq h₁ h₂ w, fourier_gammaKernel, fourier_gammaKernel_neg]
  rw [← hF, hc.fourierInv_fourier_eq (h₁.integrable_convolution B h₂)
    (hF ▸ integrable_cauchyFourierProduct p q), show f t = _ from convolution_mul]
  simp [g, neg_sub]

private theorem integral_exp_mul_eq_fourierInv_scaled (f : ℝ → ℂ) (t : ℝ) :
    (∫ x : ℝ, exp ((t * x : ℝ) * I) * f x) =
      (2 * (Real.pi : ℂ)) * 𝓕⁻ (fun w : ℝ => f (2 * Real.pi * w)) t := by
  let d : ℝ := 2 * Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  let K (x : ℝ) := exp ((t * x : ℝ) * I) * f x
  have hscale : (∫ x : ℝ, K x) = (d : ℂ) * ∫ w : ℝ, K (d * w) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hd), Complex.real_smul,
      ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hd.ne'), one_mul]
  rw [Real.fourierInv_eq']
  simp only [K, d, ofReal_mul, ofReal_ofNat] at hscale
  simp only [ofReal_mul, ofReal_ofNat]
  rw [hscale]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [smul_eq_mul, Real.inner_apply, ofReal_mul]
  congr 2
  ring

/-- The positive-frequency Cauchy Fourier integral reduced to a Gamma integral.
The exponents are `p+1` and `q+1`. In the even-beta Vandermonde expansion
with positive integral tilt, both `p` and `q` can be taken positive. -/
theorem integral_exp_mul_cauchyFactors (p : ℕ) {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, exp ((t * x : ℝ) * I) * ((1 + (x : ℂ) * I) ^ (p + 1))⁻¹ *
        ((1 - (x : ℂ) * I) ^ (q + 1))⁻¹) =
      (2 * (Real.pi : ℂ) * exp (-t) / (p.factorial * q.factorial : ℂ)) *
        ∫ u in Ioi (0 : ℝ), ((t + u : ℝ) : ℂ) ^ p * (u : ℂ) ^ q * exp (-(2 * (u : ℂ))) := by
  have hscale := integral_exp_mul_eq_fourierInv_scaled (fun x : ℝ =>
    ((1 + (x : ℂ) * I) ^ (p + 1))⁻¹ * ((1 - (x : ℂ) * I) ^ (q + 1))⁻¹) t
  simp only [ofReal_mul, ofReal_ofNat, ← mul_assoc] at hscale ⊢
  rw [hscale, fourierInv_cauchyFourierProduct p hq]
  let J (x : ℝ) := gammaKernel p x * gammaKernel q (x - t)
  have hJ : (∫ x : ℝ, J x) = ∫ u : ℝ, J (t + u) := by
    exact (integral_add_left_eq_self t (f := J)).symm
  change (2 * (Real.pi : ℂ)) * (∫ x : ℝ, J x) = _
  rw [hJ]
  have htrans : (∫ u : ℝ, J (t + u)) =
      ∫ u in Ioi (0 : ℝ), (exp (-t) / (p.factorial * q.factorial : ℂ)) *
        (((t + u : ℝ) : ℂ) ^ p * (u : ℂ) ^ q * exp (-(2 * (u : ℂ)))) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : 0 < u
    · have htu : 0 < t + u := add_pos ht hu
      simp only [J, add_sub_cancel_left, gammaKernel,
        indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu),
        indicator_of_mem (show t + u ∈ Ioi (0 : ℝ) from htu), ofReal_add]
      rw [div_mul_div_comm, div_mul_eq_mul_div]
      congr 1
      rw [show exp (-((t : ℂ) + u)) = exp (-t) * exp (-u) by rw [neg_add, exp_add]]
      rw [show exp (-(2 * (u : ℂ))) = exp (-u) * exp (-u) by rw [← exp_add]; congr 1; ring]
      ring
    · simp [J, gammaKernel, hu]
  rw [htrans, integral_const_mul, ← mul_assoc]
  push_cast
  simp [mul_div_assoc, mul_assoc]

private theorem integral_gammaKernel_two (k : ℕ) :
    (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ k * exp (-(2 * (u : ℂ)))) =
      (k.factorial : ℂ) * ((2 : ℂ) ^ (k + 1))⁻¹ := by
  rw [integral_gammaMonomial k (z := 2) (by norm_num), mul_comm]

private theorem integrableOn_gammaKernel_two (k : ℕ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ k * exp (-(2 * (u : ℂ)))) (Ioi 0) := by
  have h : IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(2 * u))) (Ioi 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := 2)
        (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)) one_pos (by positivity))
  refine h.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu', norm_exp]
  simp [mul_re]

/-- The scalar Cauchy Fourier integral is an exponential times a finite
polynomial on the positive half-line. -/
theorem integral_exp_mul_cauchyFactors_eq_sum (p : ℕ) {q : ℕ} (hq : 0 < q) {t : ℝ}
    (ht : 0 < t) :
    (∫ x : ℝ, exp ((t * x : ℝ) * I) * ((1 + (x : ℂ) * I) ^ (p + 1))⁻¹ *
        ((1 - (x : ℂ) * I) ^ (q + 1))⁻¹) =
      (2 * (Real.pi : ℂ) * exp (-t) / (p.factorial * q.factorial : ℂ)) *
        ∑ k ∈ Finset.range (p + 1),
          ((p.choose k : ℂ) * (t : ℂ) ^ (p - k) * ((q + k).factorial : ℂ)) *
            ((2 : ℂ) ^ (q + k + 1))⁻¹ := by
  rw [integral_exp_mul_cauchyFactors p hq ht]
  congr 1
  let f (k : ℕ) (u : ℝ) := ((p.choose k : ℂ) * (t : ℂ) ^ (p - k)) *
    ((u : ℂ) ^ (q + k) * exp (-(2 * (u : ℂ))))
  calc
    _ = ∫ u in Ioi (0 : ℝ), ∑ k ∈ Finset.range (p + 1), f k u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      dsimp only
      rw [ofReal_add, add_comm (t : ℂ) (u : ℂ), add_pow, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [f]
      rw [pow_add]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ => (integrableOn_gammaKernel_two (q + k)).const_mul _)]
      apply Finset.sum_congr rfl
      intro k _
      change (∫ u in Ioi (0 : ℝ), f k u) = _
      unfold f
      rw [integral_const_mul, integral_gammaKernel_two]
      simp only [mul_assoc]

/-- A scalar Cauchy factor with only a lower-half-plane pole has
zero positive-frequency Fourier integral. -/
theorem integral_exp_mul_lowerCauchyFactor_eq_zero {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, exp ((t * x : ℝ) * I) * ((1 - (x : ℂ) * I) ^ (q + 1))⁻¹) = 0 := by
  let g (x : ℝ) := gammaKernel q (-x)
  have hg : Integrable g := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
    (integrable_gammaKernel q)
  have hc : Continuous g := (continuous_gammaKernel hq).comp continuous_neg
  have hF : 𝓕 g = fun w : ℝ => ((1 - (2 * (Real.pi : ℂ) * w) * I) ^ (q + 1))⁻¹ :=
    funext (fourier_gammaKernel_neg q)
  have hI : Integrable (𝓕 g) := by
    rw [hF]
    refine (integrable_inv_one_add_mul_sq (b := 2 * Real.pi) (by positivity)).mono' (by fun_prop) ?_
    refine ae_of_all _ fun w => ?_
    let x : ℝ := 2 * Real.pi * w
    simp only [← ofReal_ofNat (n := 2), ← ofReal_mul]
    change ‖((1 - (x : ℂ) * I) ^ (q + 1))⁻¹‖ ≤ (1 + x ^ 2)⁻¹
    have hs : ‖1 - (x : ℂ) * I‖ ^ 2 = 1 + x ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp [mul_re, mul_im, pow_two]
    have hb : 1 ≤ ‖1 - (x : ℂ) * I‖ := by
      nlinarith [sq_nonneg x, norm_nonneg (1 - (x : ℂ) * I)]
    rw [norm_inv, norm_pow, ← hs]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hb (by omega))
  have hinv := congrFun (hc.fourierInv_fourier_eq hg hI) t
  rw [hF] at hinv
  rw [integral_exp_mul_eq_fourierInv_scaled]
  simp only [ofReal_mul, ofReal_ofNat]
  rw [hinv]
  simp [g, gammaKernel, not_lt_of_ge (neg_nonpos.mpr ht.le)]

end CircJacMoments
