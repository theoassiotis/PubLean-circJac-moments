module

public import CircJacMoments.ForresterFiniteCharacteristic
import Mathlib.Data.Nat.Choose.Cast

/-! Binomial centering of the squarefree circular coefficients gives the
finite even trace moments. Only powers up to the tilt's integrable degree
are needed, so the Fourier identity is unnecessary for this step. -/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators

namespace CircJacMoments

noncomputable section

/-- The shift produced by one auxiliary variable of the torus integral. -/
def forresterShiftedTrace {N : ℕ} (x : Tuple N) : ℂ :=
  ((N : ℂ) - Complex.I * (trace x : ℂ)) / 2

private theorem integrable_complex_trace_pow_huaPickrell {N : ℕ} (hN : 0 < N) {β : ℝ}
    (hβ : 0 ≤ β) {s k : ℕ} (hk : k ≤ 2 * s) :
    Integrable (fun x : Tuple N => (trace x : ℂ) ^ k) (huaPickrellLaw N β ((s : ℝ) : ℂ)) := by
  have hs : -(1 / 2 : ℝ) < ((s : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hkr : (k : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hk
  have h := integrable_absPower_trace_huaPickrellLaw hN hβ hs (p := (k : ℝ))
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg k))
    (by simp only [Complex.ofReal_re]; linarith)
  have hmeas : Continuous (fun x : Tuple N => (trace x : ℂ) ^ k) := by
    unfold trace
    exact ((Complex.continuous_ofReal.comp
      (continuous_finsetSum univ fun i _ => continuous_apply i)).pow k)
  refine h.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, absPower, Real.rpow_natCast, le_refl]

/-- All the auxiliary coefficients lie in the actual finite moment range. -/
theorem integrable_forresterShiftedTrace_pow {N : ℕ} (hN : 0 < N) {β : ℝ}
    (hβ : 0 ≤ β) {s k : ℕ} (hk : k ≤ 2 * s) :
    Integrable (fun x : Tuple N => forresterShiftedTrace x ^ k)
      (huaPickrellLaw N β ((s : ℝ) : ℂ)) := by
  have hW (x : Tuple N) :
      forresterShiftedTrace x = (-Complex.I / 2) * (trace x : ℂ) + (N : ℂ) / 2 := by
    unfold forresterShiftedTrace
    ring
  let c (j : ℕ) : ℂ := (-Complex.I / 2) ^ j * ((N : ℂ) / 2) ^ (k - j) * (k.choose j : ℂ)
  refine (integrable_finsetSum (range (k + 1)) (f := fun j x => c j * (trace x : ℂ) ^ j)
    (fun j hj => (integrable_complex_trace_pow_huaPickrell hN hβ (s := s)
      ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk)).const_mul _)).congr ?_
  filter_upwards [] with x
  rw [hW, add_pow]
  apply sum_congr rfl
  intro j _
  dsimp only [c]
  rw [mul_pow]
  ring

private theorem choose_mul_factorial_cast {r k : ℕ} (hk : k ≤ r) :
    (r.choose k : ℂ) * (k.factorial : ℂ) =
      (r.factorial : ℂ) / ((r - k).factorial : ℂ) := by
  apply (eq_div_iff (by exact_mod_cast (Nat.factorial_ne_zero (r - k)))).mpr
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

/-- Convert the shifted trace moments supplied by the squarefree coefficients
into the finite normalized even trace evaluation used in Section 4. -/
theorem evenTraceMoment_of_shiftedTraceMoments {N : ℕ} (hN : 0 < N)
    {β : ℝ} (hβ : 0 ≤ β) {s h : ℕ} (hh : h ≤ s)
    (hF : ∀ k : ℕ, k ≤ 2 * h →
      ((2 : ℂ) / (N : ℂ)) ^ k *
        (∫ x : Tuple N, forresterShiftedTrace x ^ k
          ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) =
        (k.factorial : ℂ) * (forresterScaledJackCoefficient N β s k : ℂ)) :
    (∫ x : Tuple N, (trace x / (N : ℝ)) ^ (2 * h)
      ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) =
      (-1 : ℝ) ^ h * ((2 * h).factorial : ℝ) *
        forresterScaledCharacteristicCoefficient N β s (2 * h) := by
  let r := 2 * h
  let μ := huaPickrellLaw N β ((s : ℝ) : ℂ)
  let c (k : ℕ) : ℂ := (-1) ^ (r - k) * (r.choose k : ℂ)
  let d : ℂ := (2 : ℂ) / (N : ℂ)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he (x : Tuple N) :
      (-Complex.I) * ((trace x : ℂ) / (N : ℂ)) = d * forresterShiftedTrace x + (-1) := by
    unfold d forresterShiftedTrace
    field_simp
    ring
  have hpow : (-Complex.I) ^ r = ((-1 : ℝ) ^ h : ℂ) := by
    simp only [r, pow_mul, neg_sq, Complex.I_sq, Complex.ofReal_neg,
      Complex.ofReal_one]
  have hbin (x : Tuple N) :
      ((-1 : ℝ) ^ h : ℂ) * ((trace x : ℂ) / (N : ℂ)) ^ r =
      ∑ k ∈ range (r + 1), c k * (d ^ k * forresterShiftedTrace x ^ k) := by
    rw [← hpow, ← mul_pow, he, add_pow]
    apply sum_congr rfl
    intro k _
    dsimp only [c]
    rw [mul_pow]
    ring
  have hint (k : ℕ) (hk : k ∈ range (r + 1)) :
      Integrable (fun x : Tuple N => c k * (d ^ k * forresterShiftedTrace x ^ k)) μ := by
    have hks := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (Nat.mul_le_mul_left 2 hh)
    exact ((integrable_forresterShiftedTrace_pow hN hβ (s := s) hks).const_mul _).const_mul _
  have hint_eq := congrArg (fun f : Tuple N → ℂ => ∫ x, f x ∂μ) (funext hbin)
  rw [integral_const_mul, integral_finsetSum _ hint] at hint_eq
  simp_rw [integral_const_mul] at hint_eq
  have hrhs :
      (∑ k ∈ range (r + 1), c k * (d ^ k * ∫ x : Tuple N, forresterShiftedTrace x ^ k ∂μ)) =
        (r.factorial : ℂ) * (forresterScaledCharacteristicCoefficient N β s r : ℂ) := by
    unfold forresterScaledCharacteristicCoefficient
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkr : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [show d ^ k * (∫ x : Tuple N, forresterShiftedTrace x ^ k ∂μ) =
      (k.factorial : ℂ) * (forresterScaledJackCoefficient N β s k : ℂ) from hF k hkr]
    unfold c
    rw [mul_assoc ((-1 : ℂ) ^ (r - k)), ← mul_assoc ((r.choose k : ℂ)),
      choose_mul_factorial_cast hkr]
    ring
  rw [hrhs, ← Complex.ofReal_pow] at hint_eq
  have hre := congrArg Complex.re hint_eq
  have hcoe : (fun x : Tuple N => ((trace x : ℂ) / (N : ℂ)) ^ r) =
      fun x => (((trace x / (N : ℝ)) ^ r : ℝ) : ℂ) := by
    funext x
    push_cast
    rfl
  rw [hcoe, integral_complex_ofReal] at hre
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] at hre
  change (∫ x : Tuple N, (trace x / (N : ℝ)) ^ r ∂μ) = _
  have ht : ((-1 : ℝ) ^ h) * ((-1 : ℝ) ^ h) = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = (-1 : ℝ) ^ h * ((-1 : ℝ) ^ h * ∫ x : Tuple N, (trace x / (N : ℝ)) ^ r ∂μ) := by
      rw [← mul_assoc, ht, one_mul]
    _ = _ := by rw [hre, mul_assoc]

end

end CircJacMoments
