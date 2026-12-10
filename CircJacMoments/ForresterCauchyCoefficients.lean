module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import CircJacMoments.Proposition22
import CircJacMoments.OrderedTrace
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Positive-side coefficient extraction for Forrester's finite Cauchy
characteristic function. The finite Jack characteristic identity itself
is supplied as an explicit equality on positive real arguments. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Polynomial ProbabilityTheory Topology

namespace CircJacMoments

private theorem memLp_id_nat_of_integrable_abs_pow {μ : Measure ℝ} {r : ℕ}
    (hr : Integrable (fun x : ℝ => |x| ^ r) μ) : MemLp id r μ := by
  by_cases h : r = 0
  · subst r
    simpa only [Nat.cast_zero] using
      (memLp_zero_iff_aestronglyMeasurable (μ := μ)).mpr
        (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
  · have hn : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast h
    apply (integrable_norm_rpow_iff
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable hn (by simp)).mp
    simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] using hr

/-- A positive-side smooth characteristic formula determines the ordinary
derivative at zero, through the order of the finite absolute moment. -/
theorem charFun_moment_eq_iteratedDeriv_of_positive {μ : Measure ℝ} [IsFiniteMeasure μ]
    {r : ℕ} {g : ℝ → ℂ} (hr : Integrable (fun x : ℝ => |x| ^ r) μ)
    (hg : ContDiff ℝ r g) (heq : ∀ t : ℝ, 0 < t → charFun μ t = g t) :
    Complex.I ^ r * ((∫ x : ℝ, x ^ r ∂μ) : ℂ) = iteratedDeriv r g 0 := by
  have hLp := memLp_id_nat_of_integrable_abs_pow hr
  have hchar := (contDiff_charFun hLp).continuous_iteratedDeriv r le_rfl
  have hg' := hg.continuous_iteratedDeriv r le_rfl
  have heq' : EqOn (charFun μ) g (Ioi (0 : ℝ)) := fun t ht => heq t ht
  have hlim :
      iteratedDeriv r (charFun μ) 0 = iteratedDeriv r g 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (hchar.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hg'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((heq'.iteratedDeriv_of_isOpen isOpen_Ioi r).eventuallyEq_of_mem self_mem_nhdsWithin)
  rw [iteratedDeriv_charFun_zero hLp] at hlim
  simpa only [← Complex.ofReal_pow, integral_complex_ofReal] using hlim

/-- The coefficient of `t^r` in `exp (a*t) * P(t)`. -/
def expPolynomialTaylorCoeff (a : ℂ) (P : ℂ[X]) (r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (r + 1), P.coeff j * a ^ (r - j) / ((r - j).factorial : ℂ)

private theorem iteratedDeriv_cexp_ofReal (a : ℂ) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ => Complex.exp (a * (t : ℂ))) =
      fun t : ℝ => a ^ r * Complex.exp (a * (t : ℂ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h : HasDerivAt (fun z : ℂ => Complex.exp (a * z))
          (a * Complex.exp (a * (t : ℂ))) (t : ℂ) := by
      refine (((hasDerivAt_id (t : ℂ)).const_mul a).cexp).congr_deriv ?_
      simp only [id_eq, mul_one]
      ring
    rw [(h.comp_ofReal.const_mul (a ^ r)).deriv, pow_succ, mul_assoc]

private theorem iteratedDeriv_polynomial_eval_ofReal (P : ℂ[X]) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ => P.eval (t : ℂ)) =
      fun t : ℝ => ((Polynomial.derivative : ℂ[X] → ℂ[X])^[r] P).eval (t : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(((Polynomial.derivative : ℂ[X] → ℂ[X])^[r] P).hasDerivAt (t : ℂ)).comp_ofReal.deriv,
      Function.iterate_succ_apply']

private theorem iteratedDeriv_polynomial_eval_ofReal_zero (P : ℂ[X]) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ => P.eval (t : ℂ)) 0 =
      (r.factorial : ℂ) * P.coeff r := by
  simp [iteratedDeriv_polynomial_eval_ofReal, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative,
    Nat.descFactorial_self, nsmul_eq_mul]

private theorem contDiff_eval_polynomial_ofReal (P : ℂ[X]) (r : ℕ) :
    ContDiff ℝ r (fun t : ℝ => P.eval (t : ℂ)) := by
  have h : ContDiff ℝ r (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  simp_rw [P.eval_eq_sum_range]
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (h.pow i)

private theorem contDiff_cexp_const_mul_ofReal (a : ℂ) (r : ℕ) :
    ContDiff ℝ r (fun t : ℝ => Complex.exp (a * (t : ℂ))) := by
  have h : ContDiff ℝ r (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.mul h).cexp

/-- The coefficient in the finite exponential-polynomial germ equals the
corresponding derivative divided by the factorial. -/
theorem iteratedDeriv_exp_polynomial_zero (a : ℂ) (P : ℂ[X]) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ => Complex.exp (a * (t : ℂ)) * P.eval (t : ℂ)) 0 =
      (r.factorial : ℂ) * expPolynomialTaylorCoeff a P r := by
  have hp := contDiff_eval_polynomial_ofReal P r
  have he := contDiff_cexp_const_mul_ofReal a r
  have hcomm : (fun t : ℝ => Complex.exp (a * (t : ℂ)) * P.eval (t : ℂ)) =
      fun t : ℝ => P.eval (t : ℂ) * Complex.exp (a * (t : ℂ)) :=
    funext fun _ => mul_comm _ _
  rw [hcomm, iteratedDeriv_fun_mul hp.contDiffAt he.contDiffAt, expPolynomialTaylorCoeff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [iteratedDeriv_polynomial_eval_ofReal_zero, iteratedDeriv_cexp_ofReal,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hchoose : (r.choose j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ) =
      (r.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
  rw [← hchoose]
  have hfac : ((r - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - j)
  field_simp

/-- Extract an ordinary moment from a finite exponential-polynomial
formula for the characteristic function on the positive real axis. -/
theorem charFun_moment_eq_expPolynomialCoeff_of_positive {μ : Measure ℝ} [IsFiniteMeasure μ]
    {r : ℕ} (hr : Integrable (fun x : ℝ => |x| ^ r) μ) (a : ℂ) (P : ℂ[X])
    (hform : ∀ t : ℝ, 0 < t →
      charFun μ t = Complex.exp (a * (t : ℂ)) * P.eval (t : ℂ)) :
    Complex.I ^ r * ((∫ x : ℝ, x ^ r ∂μ) : ℂ) =
      (r.factorial : ℂ) * expPolynomialTaylorCoeff a P r := by
  have he := contDiff_cexp_const_mul_ofReal a r
  exact (charFun_moment_eq_iteratedDeriv_of_positive hr
    (he.mul (contDiff_eval_polynomial_ofReal P r)) hform).trans
    (iteratedDeriv_exp_polynomial_zero a P r)

private def finiteCoefficientPolynomial (d : ℕ) (c : ℕ → ℝ) : ℂ[X] :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (c j : ℂ)

private theorem finiteCoefficientPolynomial_eval_ofReal (d : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (finiteCoefficientPolynomial d c).eval (t : ℂ) =
      ((∑ j ∈ Finset.range (d + 1), c j * t ^ j : ℝ) : ℂ) := by
  simp [finiteCoefficientPolynomial, Polynomial.eval_finsetSum]

private theorem finiteCoefficientPolynomial_coeff (d : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    (finiteCoefficientPolynomial d c).coeff j = ((if j ≤ d then c j else 0 : ℝ) : ℂ) := by
  simp [finiteCoefficientPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    apply_ite Complex.ofReal]

/-- A real finite coefficient array version of positive-side extraction.
The sign comes from the factor `I^(2*h)` in the characteristic derivative. -/
theorem integral_evenPow_eq_expFinsetCoeff_of_positive {μ : Measure ℝ} [IsFiniteMeasure μ]
    {h : ℕ} (hr : Integrable (fun x : ℝ => |x| ^ (2 * h)) μ) (a : ℝ) (d : ℕ) (c : ℕ → ℝ)
    (hform : ∀ t : ℝ, 0 < t → charFun μ t =
      ((Real.exp (a * t) * ∑ j ∈ Finset.range (d + 1), c j * t ^ j : ℝ) : ℂ)) :
    (∫ x : ℝ, x ^ (2 * h) ∂μ) = (-1 : ℝ) ^ h * ((2 * h).factorial : ℝ) *
      ∑ j ∈ Finset.range (2 * h + 1),
        (if j ≤ d then c j else 0) * a ^ (2 * h - j) / ((2 * h - j).factorial : ℝ) := by
  let P := finiteCoefficientPolynomial d c
  let B : ℝ := ∑ j ∈ Finset.range (2 * h + 1),
    (if j ≤ d then c j else 0) * a ^ (2 * h - j) / ((2 * h - j).factorial : ℝ)
  have hP (t : ℝ) (ht : 0 < t) :
      charFun μ t = Complex.exp ((a : ℂ) * (t : ℂ)) * P.eval (t : ℂ) := by
    rw [hform t ht, finiteCoefficientPolynomial_eval_ofReal]
    push_cast
    rfl
  have hCoeff : expPolynomialTaylorCoeff (a : ℂ) P (2 * h) = (B : ℂ) := by
    unfold expPolynomialTaylorCoeff B
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [finiteCoefficientPolynomial_coeff]
  have hm := charFun_moment_eq_expPolynomialCoeff_of_positive hr (a : ℂ) P hP
  rw [pow_mul, Complex.I_sq, hCoeff] at hm
  have hsign : (-1 : ℂ) ^ h * (-1 : ℂ) ^ h = 1 := by
    rw [← mul_pow]
    norm_num
  have hmul := congrArg (fun x : ℂ => (-1 : ℂ) ^ h * x) hm
  change (-1 : ℂ) ^ h * ((-1 : ℂ) ^ h * ((∫ x : ℝ, x ^ (2 * h) ∂μ) : ℂ)) =
    (-1 : ℂ) ^ h * (((2 * h).factorial : ℂ) * (B : ℂ)) at hmul
  rw [← mul_assoc, hsign, one_mul] at hmul
  change (∫ x : ℝ, x ^ (2 * h) ∂μ) = (-1 : ℝ) ^ h * ((2 * h).factorial : ℝ) * B
  apply Complex.ofReal_injective
  push_cast
  simpa only [mul_assoc, ← Complex.ofReal_pow, integral_complex_ofReal] using hmul

/-- The corresponding even moment of a measurable statistic, using the
characteristic function of its pushforward. -/
theorem integral_statistic_evenPow_eq_expFinsetCoeff_of_positive {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X)
    {h : ℕ} (hr : Integrable (fun x => |X x| ^ (2 * h)) μ)
    (a : ℝ) (d : ℕ) (c : ℕ → ℝ)
    (hform : ∀ t : ℝ, 0 < t → charFun (Measure.map X μ) t =
      ((Real.exp (a * t) * ∑ j ∈ Finset.range (d + 1), c j * t ^ j : ℝ) : ℂ)) :
    (∫ x, X x ^ (2 * h) ∂μ) = (-1 : ℝ) ^ h * ((2 * h).factorial : ℝ) *
      ∑ j ∈ Finset.range (2 * h + 1),
        (if j ≤ d then c j else 0) * a ^ (2 * h - j) / ((2 * h - j).factorial : ℝ) := by
  have habs : Measurable (fun y : ℝ => |y| ^ (2 * h)) := by fun_prop
  have hpow : Measurable (fun y : ℝ => y ^ (2 * h)) := measurable_id.pow_const _
  have hi : Integrable (fun y : ℝ => |y| ^ (2 * h)) (Measure.map X μ) :=
    (integrable_map_measure habs.aestronglyMeasurable hX.aemeasurable).2 hr
  have he := integral_evenPow_eq_expFinsetCoeff_of_positive hi a d c hform
  rw [integral_map hX.aemeasurable hpow.aestronglyMeasurable] at he
  exact he

/-- Forrester's finite positive-side characteristic input, at the scaled
trace, gives the even trace moment in its full integer range. -/
theorem integral_huaPickrell_scaledTrace_evenPow_eq_expFinsetCoeff_of_positive
    {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {s h : ℕ} (hhs : h ≤ s)
    (d : ℕ) (c : ℕ → ℝ)
    (hform : ∀ t : ℝ, 0 < t →
      charFun (Measure.map (fun x : Tuple N => trace x / (N : ℝ))
        (huaPickrellLaw N β ((s : ℝ) : ℂ))) t =
      ((Real.exp (-t) * ∑ j ∈ Finset.range (d + 1), c j * t ^ j : ℝ) : ℂ)) :
    (∫ x : Tuple N, (trace x / (N : ℝ)) ^ (2 * h) ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) =
      (-1 : ℝ) ^ h * ((2 * h).factorial : ℝ) * ∑ j ∈ Finset.range (2 * h + 1),
        (if j ≤ d then c j else 0) * (-1 : ℝ) ^ (2 * h - j) /
          ((2 * h - j).factorial : ℝ) := by
  have hτ : -(1 / 2 : ℝ) < ((s : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  let _ := isProbabilityMeasure_huaPickrellLaw N hβ.le hτ
  have hsreal : (h : ℝ) ≤ (s : ℝ) := by exact_mod_cast hhs
  have hj : ((2 * h : ℕ) : ℝ) < 2 * ((s : ℝ) : ℂ).re + 1 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_re]
    linarith
  have hi : Integrable (fun x : Tuple N => |trace x| ^ (2 * h))
      (huaPickrellLaw N β ((s : ℝ) : ℂ)) := by
    simpa only [absPower, Real.rpow_natCast] using
      integrable_absPower_trace_huaPickrellLaw hN hβ.le hτ (by
        linarith [Nat.cast_nonneg (α := ℝ) (2 * h)]) hj
  have hscale : Integrable (fun x : Tuple N => |trace x / (N : ℝ)| ^ (2 * h))
      (huaPickrellLaw N β ((s : ℝ) : ℂ)) := by
    simpa only [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), div_pow] using
      hi.div_const ((N : ℝ) ^ (2 * h))
  exact integral_statistic_evenPow_eq_expFinsetCoeff_of_positive
    (measurable_trace.div_const _) hscale (-1) d c (by simpa only [neg_one_mul] using hform)

end CircJacMoments

end
