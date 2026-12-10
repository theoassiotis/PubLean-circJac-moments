module

public import CircJacMoments.Proposition22
public import CauchyMoments.PositiveRational
public import CircJacMoments.FiniteDiagonalReduction
import CircJacMoments.EvenMomentContinuation
import CauchyMoments.GeneralizedCauchyRational
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

                                                                         
                                                                                   
                                                                   
                                                                       
                                                                             

@[expose] public section

open MeasureTheory Set CauchyMoments
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

open MvPolynomial in
private def rationalityVandermonde (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  ∑ σ : Equiv.Perm (Fin N), C ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, X (σ i) ^ i.val

open MvPolynomial in
private def traceVandermondePower (N m k : ℕ) : MvPolynomial (Fin N) ℝ :=
  (∑ i : Fin N, X i) ^ (2 * k) * rationalityVandermonde N ^ (2 * m)

private theorem eval_rationalityVandermonde {N : ℕ} (x : Tuple N) :
    MvPolynomial.eval x (rationalityVandermonde N) = (Matrix.vandermonde x).det := by
  classical
  rw [Matrix.det_apply']
  simp only [rationalityVandermonde, map_sum, map_mul, map_prod, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.vandermonde_apply]

private theorem vandermonde_pow_eq_pairs {N : ℕ} (m : ℕ) (x : Tuple N) :
    (Matrix.vandermonde x).det ^ (2 * m) =
      ∏ p ∈ pairs N, |x p.1 - x p.2| ^ (2 * (m : ℝ)) := by
  classical
  rw [Matrix.det_vandermonde]
  simp_rw [← Finset.prod_pow]
  rw [pairs, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  have hi : Finset.Ioi i = Finset.univ.filter (fun j : Fin N => i < j) := by
    ext j
    simp
  rw [hi, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs
  · have he : Even (2 * m) := ⟨m, two_mul m⟩
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast,
      abs_sub_comm, he.pow_abs]
  · rfl

open MvPolynomial in
private theorem degreeOf_rationalityVandermonde (N : ℕ) (i : Fin N) :
    (rationalityVandermonde N).degreeOf i ≤ N - 1 := by
  classical
  unfold rationalityVandermonde
  apply (degreeOf_sum_le i Finset.univ _).trans
  apply Finset.sup_le
  intro σ _
  apply (degreeOf_C_mul_le _ i _).trans
  have he : (∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℝ) ^ j.val) =
      ∏ j : Fin N, X j ^ (σ.symm j).val := by
    simpa only [Equiv.symm_apply_apply] using
      Equiv.prod_comp σ (fun j => (X j : MvPolynomial (Fin N) ℝ) ^ (σ.symm j).val)
  rw [he]
  apply (degreeOf_prod_le i Finset.univ _).trans
  have hsum : (∑ j : Fin N, (X j ^ (σ.symm j).val : MvPolynomial (Fin N) ℝ).degreeOf i) =
      (σ.symm i).val := by
    rw [Finset.sum_eq_single i]
    · exact degreeOf_X_self_pow i _
    · intro j _ hji
      exact degreeOf_X_pow_of_ne _ hji.symm
    · simp
  rw [hsum]
  omega

open MvPolynomial in
private theorem degreeOf_traceVandermondePower (N m k : ℕ) (i : Fin N) :
    (traceVandermondePower N m k).degreeOf i ≤ 2 * (m * (N - 1) + k) := by
  classical
  have ht : (∑ j : Fin N, (X j : MvPolynomial (Fin N) ℝ)).degreeOf i ≤ 1 := by
    apply (degreeOf_sum_le i Finset.univ _).trans
    apply Finset.sup_le
    intro j _
    rw [degreeOf_X]
    split_ifs <;> omega
  unfold traceVandermondePower
  calc
    _ ≤ ((∑ j : Fin N, (X j : MvPolynomial (Fin N) ℝ)) ^ (2 * k)).degreeOf i +
        (rationalityVandermonde N ^ (2 * m)).degreeOf i := degreeOf_mul_le _ _ _
    _ ≤ (2 * k) * 1 + (2 * m) * (N - 1) := add_le_add
      ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ ht))
      ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (degreeOf_rationalityVandermonde N i)))
    _ = _ := by ring

private def cauchyExponent (N m h : ℕ) (t : PositiveParameter) : ℝ :=
  t.val - 1 / 2 + ((m * (N - 1) + h + 1 : ℕ) : ℝ)

private def shiftedParameter (h : ℕ) (t : PositiveParameter) : ℝ := t.val + ((h : ℝ) - 1 / 2)

private theorem shiftedParameter_admissible (h : ℕ) (t : PositiveParameter) :
    -(1 / 2 : ℝ) < shiftedParameter h t := by
  unfold shiftedParameter
  linarith [t.property, Nat.cast_nonneg (α := ℝ) h]

private theorem cauchyExponent_eq {N : ℕ} (hN : 0 < N) (m h : ℕ) (t : PositiveParameter) :
    cauchyExponent N m h t = shiftedParameter h t + (m : ℝ) * ((N : ℝ) - 1) + 1 := by
  unfold cauchyExponent shiftedParameter
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
  ring

private theorem trace_huaPickrellWeight_finite_expansion (N m h k : ℕ) (hN : 0 < N) :
    ∃ (S : Finset (Fin N →₀ ℕ)) (c : (Fin N →₀ ℕ) → ℝ),
      (∀ d ∈ S, ∀ i : Fin N, d i ≤ 2 * (m * (N - 1) + k)) ∧
      ∀ (t : PositiveParameter) (x : Tuple N),
        trace x ^ (2 * k) * huaPickrellWeight (2 * (m : ℝ)) (shiftedParameter h t : ℂ) x =
          ∑ d ∈ S, c d * ∏ i : Fin N, (x i ^ d i * cauchyWeight (cauchyExponent N m h t) (x i)) := by
  classical
  let P := traceVandermondePower N m k
  refine ⟨P.support, P.coeff, ?_, ?_⟩
  · intro d hd i
    exact (MvPolynomial.le_degreeOf_of_mem_support i hd).trans
      (degreeOf_traceVandermondePower N m k i)
  · intro t x
    have hPoly : MvPolynomial.eval x P = trace x ^ (2 * k) *
        ∏ p ∈ pairs N, |x p.1 - x p.2| ^ (2 * (m : ℝ)) := by
      simp only [P, traceVandermondePower, map_mul, map_pow, map_sum, MvPolynomial.eval_X,
        eval_rationalityVandermonde, vandermonde_pow_eq_pairs, trace]
    have hWeight : huaPickrellWeight (2 * (m : ℝ)) (shiftedParameter h t : ℂ) x =
        (∏ p ∈ pairs N, |x p.1 - x p.2| ^ (2 * (m : ℝ))) *
          ∏ i : Fin N, cauchyWeight (cauchyExponent N m h t) (x i) := by
      unfold huaPickrellWeight
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, Real.exp_zero, mul_one]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      unfold cauchyWeight
      rw [cauchyExponent_eq hN]
      congr 1
      ring
    rw [hWeight, ← mul_assoc, ← hPoly]
    rw [MvPolynomial.eval_eq' x P, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_assoc, Finset.prod_mul_distrib]

private def scalarMomentRatio (N m h d : ℕ) (t : PositiveParameter) : ℝ :=
  (∫ x : ℝ, x ^ d * cauchyWeight (cauchyExponent N m h t) x) /
    (∫ x : ℝ, cauchyWeight (cauchyExponent N m h t) x)

private theorem rational_scalarMomentRatio (N m h d : ℕ) (hd : d ≤ 2 * (m * (N - 1) + h)) :
    RationalOnPositive (scalarMomentRatio N m h d) := by
  let K := m * (N - 1) + h + 1
  have hK : 0 < K := by omega
  have hdeg : d ≤ 2 * (K - 1) := by simpa [K] using hd
  convert rationalOnPositive_generalizedCauchyMonomialRatio K hK d hdeg using 1
  funext t
  have ht : (-1 : ℝ) / 2 < t.val - 1 / 2 := by linarith [t.property]
  unfold scalarMomentRatio cauchyExponent
  change _ / (∫ x : ℝ, cauchyWeight (t.val - 1 / 2 + (K : ℝ)) x) = _
  rw [integral_cauchyWeight_eq_referenceNorm (t.val - 1 / 2) K ht hK]

private theorem integral_cauchyExponent_weight_pos (N m h : ℕ) (t : PositiveParameter) :
    0 < ∫ x : ℝ, cauchyWeight (cauchyExponent N m h t) x := by
  let K := m * (N - 1) + h + 1
  have hK : 0 < K := by omega
  have ht : (-1 : ℝ) / 2 < t.val - 1 / 2 := by linarith [t.property]
  change 0 < ∫ x : ℝ, cauchyWeight (t.val - 1 / 2 + (K : ℝ)) x
  rw [integral_cauchyWeight_eq_referenceNorm (t.val - 1 / 2) K ht hK]
  exact generalizedCauchyReferenceNorm_pos _ _ _ _

private theorem integrable_coordinate_monomial {N m h d : ℕ}
    (hd : d ≤ 2 * (m * (N - 1) + h)) (t : PositiveParameter) :
    Integrable (fun x : ℝ => x ^ d * cauchyWeight (cauchyExponent N m h t) x) := by
  apply integrable_cauchyMonomial
  have hd' : (d : ℝ) ≤ ((2 * (m * (N - 1) + h) : ℕ) : ℝ) := by exact_mod_cast hd
  unfold cauchyExponent
  push_cast at hd' ⊢
  linarith [t.property]

private def scaledRawHuaPickrellMoment (N m h k : ℕ) (t : PositiveParameter) : ℝ :=
  (∫ x : Tuple N, trace x ^ (2 * k) * huaPickrellWeight (2 * (m : ℝ)) (shiftedParameter h t : ℂ) x) /
    (∫ y : ℝ, cauchyWeight (cauchyExponent N m h t) y) ^ N

private theorem rational_scaledRawHuaPickrellMoment (N m h k : ℕ) (hN : 0 < N) (hk : k ≤ h) :
    RationalOnPositive (scaledRawHuaPickrellMoment N m h k) := by
  obtain ⟨S, c, hDegree, hExpand⟩ := trace_huaPickrellWeight_finite_expansion N m h k hN
  have hd (d : Fin N →₀ ℕ) (hds : d ∈ S) (i : Fin N) : d i ≤ 2 * (m * (N - 1) + h) := by
    have hi := hDegree d hds i
    omega
  have hRat := RationalOnPositive.finset_sum S (fun d t => c d * ∏ i : Fin N, scalarMomentRatio N m h (d i) t)
    (fun d hds => RationalOnPositive.const_mul _ <|
      RationalOnPositive.finset_prod Finset.univ _ (fun i _ => rational_scalarMomentRatio N m h (d i) (hd d hds i)))
  convert hRat using 1
  funext t
  unfold scaledRawHuaPickrellMoment
  simp_rw [hExpand]
  have hFI (d : Fin N →₀ ℕ) (hds : d ∈ S) : Integrable (fun x : Tuple N =>
      c d * ∏ i : Fin N, (x i ^ d i * cauchyWeight (cauchyExponent N m h t) (x i))) := by
    apply Integrable.const_mul
    have hi := Integrable.fintype_prod (fun i : Fin N => integrable_coordinate_monomial (hd d hds i) t)
    simpa only [volume_pi] using hi
  rw [integral_finsetSum S hFI, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_const_mul, mul_div_assoc]
  congr 1
  rw [integral_fintype_prod_volume_eq_prod (fun i : Fin N =>
    fun y : ℝ => y ^ d i * cauchyWeight (cauchyExponent N m h t) y)]
  simp only [scalarMomentRatio, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem integral_rawHuaPickrellLaw (N : ℕ) (β : ℝ) (τ : ℂ) (f : Tuple N → ℝ) :
    (∫ x, f x ∂rawHuaPickrellLaw N β τ) = ∫ x, f x * huaPickrellWeight β τ x := by
  unfold rawHuaPickrellLaw weightedLaw
  rw [Measure.restrict_univ, integral_withDensity_eq_integral_toReal_smul
    (measurable_huaPickrellWeight β τ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (huaPickrellWeight_nonneg β τ _), smul_eq_mul, mul_comm]

private theorem rawHuaPickrellLaw_mass_toReal (N : ℕ) (β : ℝ) (τ : ℂ) :
    (rawHuaPickrellLaw N β τ univ).toReal = ∫ x : Tuple N, huaPickrellWeight β τ x := by
  simpa [measureReal_def] using integral_rawHuaPickrellLaw N β τ (fun _ => 1)

private theorem integral_huaPickrellLaw_eq_ratio (N : ℕ) (β : ℝ) (τ : ℂ) (f : Tuple N → ℝ) :
    (∫ x, f x ∂huaPickrellLaw N β τ) =
      (∫ x, f x * huaPickrellWeight β τ x) / (∫ x : Tuple N, huaPickrellWeight β τ x) := by
  change (∫ x, f x ∂(rawHuaPickrellLaw N β τ univ)⁻¹ • rawHuaPickrellLaw N β τ) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, integral_rawHuaPickrellLaw,
    rawHuaPickrellLaw_mass_toReal, div_eq_mul_inv, mul_comm]

/-- Lemma 4.1 on the translated positive real parameter. The denominator can
be chosen without zeros anywhere on the admissible half-line. -/
theorem rationalOnPositive_huaPickrell_traceEvenMoment (N m h : ℕ) (hm : 0 < m) :
    RationalOnPositive (fun t => ∫ x : Tuple N, trace x ^ (2 * h)
      ∂huaPickrellLaw N (2 * (m : ℝ)) ((t.val + ((h : ℝ) - 1 / 2) : ℝ) : ℂ)) := by
  have hβ : 0 < 2 * (m : ℝ) := by positivity
  change RationalOnPositive (fun t => ∫ x : Tuple N, trace x ^ (2 * h)
    ∂huaPickrellLaw N (2 * (m : ℝ)) (shiftedParameter h t : ℂ))
  by_cases hN : N = 0
  · subst N
    have he (t : PositiveParameter) : (∫ x : Tuple 0, trace x ^ (2 * h)
        ∂huaPickrellLaw 0 (2 * (m : ℝ)) (shiftedParameter h t : ℂ)) = (0 : ℝ) ^ (2 * h) := by
      have hτ : -(1 / 2 : ℝ) < (shiftedParameter h t : ℂ).re := by
        simpa only [Complex.ofReal_re] using shiftedParameter_admissible h t
      let _ := isProbabilityMeasure_huaPickrellLaw 0 hβ.le hτ
      simp [trace]
    simp_rw [he]
    exact RationalOnPositive.const _
  have hN' := Nat.pos_of_ne_zero hN
  have hDen (t : PositiveParameter) : scaledRawHuaPickrellMoment N m h 0 t ≠ 0 := by
    let τ : ℂ := (shiftedParameter h t : ℂ)
    have hτ : -(1 / 2 : ℝ) < τ.re := by
      simpa only [τ, Complex.ofReal_re] using shiftedParameter_admissible h t
    have hm₀ := (rawHuaPickrellLaw_univ_pos N (2 * (m : ℝ)) τ).ne'
    have hm₁ := (huaPickrellRaw_mass_lt_top (N := N) hβ.le hτ).ne
    have hm₂ := ENNReal.toReal_pos hm₀ hm₁
    unfold scaledRawHuaPickrellMoment
    simp only [Nat.mul_zero, pow_zero, one_mul]
    rw [← rawHuaPickrellLaw_mass_toReal]
    exact div_ne_zero hm₂.ne' (pow_ne_zero _ (integral_cauchyExponent_weight_pos N m h t).ne')
  have hRat := (rational_scaledRawHuaPickrellMoment N m h h hN' le_rfl).div
    (rational_scaledRawHuaPickrellMoment N m h 0 hN' (Nat.zero_le _)) hDen
  convert hRat using 1
  funext t
  rw [integral_huaPickrellLaw_eq_ratio]
  unfold scaledRawHuaPickrellMoment
  simp only [Nat.mul_zero, pow_zero, one_mul]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ (integral_cauchyExponent_weight_pos N m h t).ne')]

/-- Lemma 4.1 for positive even β and real τ in the full moment domain.
The output gives a single quotient whose denominator has no pole there. -/
theorem huaPickrell_traceEvenMoment_rational (N m h : ℕ) (hm : 0 < m) :
    ∃ P Q : Polynomial ℝ, ∀ τ : ℝ, (h : ℝ) - 1 / 2 < τ → Q.eval τ ≠ 0 ∧
      (∫ x : Tuple N, trace x ^ (2 * h) ∂huaPickrellLaw N (2 * (m : ℝ)) (τ : ℂ)) = P.eval τ / Q.eval τ := by
  obtain ⟨P, Q, hQ, hPQ⟩ := rationalOnPositive_huaPickrell_traceEvenMoment N m h hm
  let c : ℝ := (h : ℝ) - 1 / 2
  refine ⟨P.comp (Polynomial.X - Polynomial.C c), Q.comp (Polynomial.X - Polynomial.C c), ?_⟩
  intro τ hτ
  let t : PositiveParameter := ⟨τ - c, sub_pos.mpr hτ⟩
  have he : t.val + ((h : ℝ) - 1 / 2) = τ := by
    dsimp [t, c]
    ring
  constructor
  · simpa only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hQ t
  · simpa only [he, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      using hPQ t

/-- The finite trace sum on the left of (34), with the rank-zero convention
of Proposition 3.12. -/
def finiteTraceEvenMomentSum (β τ : ℝ) (h : ℕ) : ℝ :=
  (1 / ((2 * h).factorial : ℝ)) * ∑ k ∈ Finset.range (2 * h + 1),
    (-1 : ℝ) ^ (2 * h - k) * ((2 * h).choose k : ℝ) *
      ∫ x : Tuple k, trace x ^ (2 * h) ∂huaPickrellLaw k β (τ : ℂ)

private theorem rational_finiteTraceEvenMomentSum (m h : ℕ) (hm : 0 < m) :
    RationalOnPositive (fun t => finiteTraceEvenMomentSum (2 * (m : ℝ)) (shiftedParameter h t) h) := by
  unfold finiteTraceEvenMomentSum
  apply RationalOnPositive.const_mul
  apply RationalOnPositive.finset_sum
  intro k _
  exact (rationalOnPositive_huaPickrell_traceEvenMoment k m h hm).const_mul _

private theorem rational_evenMomentFormula {β : ℝ} (hβ : 0 < β) (h : ℕ) :
    RationalOnPositive (fun t => evenMomentFormula β (shiftedParameter h t) h) := by
  unfold evenMomentFormula
  apply RationalOnPositive.const_mul
  apply RationalOnPositive.finset_sum
  intro k hk
  apply RationalOnPositive.finset_sum
  intro p _
  have hτ : RationalOnPositive (shiftedParameter h) :=
    RationalOnPositive.parameter.add (RationalOnPositive.const _)
  have hArg : RationalOnPositive (fun t => 4 * shiftedParameter h t / β) :=
    (hτ.const_mul 4).div (RationalOnPositive.const β) (fun _ => hβ.ne')
  let κ := YoungDiagram.ofPartition p
  have hRising : RationalOnPositive (fun t => generalizedRising (β / 2) (4 * shiftedParameter h t / β) κ) := by
    unfold generalizedRising
    apply RationalOnPositive.finset_prod
    intro b _
    exact (hArg.sub (RationalOnPositive.const ((b.1 : ℝ) / (β / 2)))).add
      (RationalOnPositive.const b.2)
  apply RationalOnPositive.mul
  · apply (RationalOnPositive.const _).div hRising
    intro t
    have hDomain : (h : ℝ) - 1 / 2 < shiftedParameter h t := by
      unfold shiftedParameter
      linarith [t.property]
    exact generalizedRising_partition_ne_zero hβ hDomain
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) p
  · apply RationalOnPositive.finset_prod
    intro b _
    have hAffine := (hτ.add (RationalOnPositive.const (β / 2 * (b.2 : ℝ)))).sub
      (RationalOnPositive.const b.1)
    simpa only [add_comm (shiftedParameter h _), div_eq_mul_inv] using
      hAffine.mul_const (hookProduct (β / 2) κ b)⁻¹

private theorem rationalOnPositive_eq_of_agree_on_sequence {f g : PositiveParameter → ℝ}
    (hf : RationalOnPositive f) (hg : RationalOnPositive g) (u : ℕ → PositiveParameter)
    (hu : Function.Injective (fun n => (u n).val)) (hEq : ∀ n, f (u n) = g (u n)) : f = g := by
  obtain ⟨P, Q, hQ, hP⟩ := hf
  obtain ⟨R, S, hS, hR⟩ := hg
  have hPoly : P * S = R * Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hu).mono ?_
    rintro _ ⟨n, rfl⟩
    have he := hEq n
    rw [hP, hR] at he
    simpa only [Set.mem_ofPred_eq, Polynomial.eval_mul] using
      (div_eq_div_iff (hQ (u n)) (hS (u n))).mp he
  funext t
  rw [hP, hR]
  apply (div_eq_div_iff (hQ t) (hS t)).mpr
  simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval t.val) hPoly

/-- Equation (34) on the full real moment domain at positive even β, from
its values at the Forrester integer parameters `τ ≥ h`. -/
theorem finiteTraceEvenMomentSum_eq_evenMomentFormula_of_integer_agreement
    (m h : ℕ) (hm : 0 < m)
    (hInt : ∀ n : ℕ, h ≤ n → finiteTraceEvenMomentSum (2 * (m : ℝ)) n h =
      evenMomentFormula (2 * (m : ℝ)) n h) {τ : ℝ} (hτ : (h : ℝ) - 1 / 2 < τ) :
    finiteTraceEvenMomentSum (2 * (m : ℝ)) τ h = evenMomentFormula (2 * (m : ℝ)) τ h := by
  have hβ : 0 < 2 * (m : ℝ) := by positivity
  let u (n : ℕ) : PositiveParameter := ⟨(n : ℝ) + 1 / 2, by positivity⟩
  have hu : Function.Injective (fun n => (u n).val) := by
    intro i j he
    dsimp [u] at he
    exact_mod_cast add_right_cancel he
  have hEach (n : ℕ) : shiftedParameter h (u n) = ((n + h : ℕ) : ℝ) := by
    unfold shiftedParameter u
    push_cast
    ring
  have heq := rationalOnPositive_eq_of_agree_on_sequence (rational_finiteTraceEvenMomentSum m h hm)
    (rational_evenMomentFormula hβ h) u hu (fun n => by
      rw [hEach]
      exact hInt (n + h) (by omega))
  let t : PositiveParameter := ⟨τ - ((h : ℝ) - 1 / 2), sub_pos.mpr hτ⟩
  have ht : shiftedParameter h t = τ := by
    unfold shiftedParameter t
    simp
  simpa only [ht] using congrFun heq t

theorem integral_huaPickrellLimit_evenPow_eq_finiteTraceEvenMomentSum (β τ : ℝ) (hβ : 0 < β)
    (h : ℕ) (hτ : (h : ℝ) - 1 / 2 < τ) (μ : ProbabilityMeasure ℝ)
    (hμ : IsHuaPickrellLimit β (τ : ℂ) μ) :
    Integrable (fun x : ℝ => x ^ (2 * h)) (μ : Measure ℝ) ∧
      (∫ x, x ^ (2 * h) ∂(μ : Measure ℝ)) = finiteTraceEvenMomentSum β τ h := by
  have hτ₀ : -(1 / 2 : ℝ) < (τ : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  let σ : OV.Ensembles.HPParameter := ⟨τ, hτ₀⟩
  have hr : ((2 * h : ℕ) : ℝ) < 2 * σ.value.re + 1 := by
    simp only [σ, Complex.ofReal_re, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  exact integral_huaPickrellLimit_pow_eq_finiteTraceMoments β hβ σ μ hμ (2 * h) hr

/-- The even-temperature moment formula, given the integer-parameter seed. -/
theorem integral_huaPickrellLimit_evenPow_eq_evenMomentFormula_of_integer_agreement
    (m h : ℕ) (hm : 0 < m)
    (hInt : ∀ n : ℕ, h ≤ n → finiteTraceEvenMomentSum (2 * (m : ℝ)) n h =
      evenMomentFormula (2 * (m : ℝ)) n h)
    {τ : ℝ} (hτ : (h : ℝ) - 1 / 2 < τ) (μ : ProbabilityMeasure ℝ)
    (hμ : IsHuaPickrellLimit (2 * (m : ℝ)) (τ : ℂ) μ) :
    Integrable (fun x : ℝ => x ^ (2 * h)) (μ : Measure ℝ) ∧
      (∫ x, x ^ (2 * h) ∂(μ : Measure ℝ)) = evenMomentFormula (2 * (m : ℝ)) τ h := by
  have hβ : 0 < 2 * (m : ℝ) := by positivity
  obtain ⟨hint, he⟩ := integral_huaPickrellLimit_evenPow_eq_finiteTraceEvenMomentSum
    (2 * (m : ℝ)) τ hβ h hτ μ hμ
  exact ⟨hint, he.trans (finiteTraceEvenMomentSum_eq_evenMomentFormula_of_integer_agreement
    m h hm hInt hτ)⟩

@[simp] theorem evenMomentFormula_zero (β τ : ℝ) : evenMomentFormula β τ 0 = 1 := by
  have hcells (p : Nat.Partition 0) : (YoungDiagram.ofPartition p).cells = ∅ :=
    Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition p)
  simp [evenMomentFormula, generalizedRising, rising, hcells]

/-- The degree-zero case of (7) on any probability law. -/
theorem integral_zeroPow_eq_evenMomentFormula (β τ : ℝ) (μ : ProbabilityMeasure ℝ) :
    Integrable (fun x : ℝ => x ^ (2 * 0 : ℕ)) (μ : Measure ℝ) ∧
      (∫ x, x ^ (2 * 0 : ℕ) ∂(μ : Measure ℝ)) = evenMomentFormula β τ 0 := by
  simp

end

end CircJacMoments
