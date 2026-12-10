module

public import CBetaE.JackCircularEigenfunction
public import CBetaE.JackOneBoxPieri
import Mathlib.Order.Interval.Finset.Fin

/-! The circular Laplace–Beltrami eigenfunction and Pieri rule give the
action of the degree-raising first-order operator on each monic Jack. -/

@[expose] public section

open Finset MvPolynomial CBetaE
open scoped BigOperators Classical

namespace CircJacMoments

noncomputable section

abbrev JackPolynomial (n : ℕ) := MvPolynomial (Fin n) ℝ

def jackP1 (n : ℕ) : JackPolynomial n := ∑ i, X i

def jackE0 {n : ℕ} (p : JackPolynomial n) : JackPolynomial n :=
  ∑ i, pderiv i p

def jackE2 {n : ℕ} (p : JackPolynomial n) : JackPolynomial n :=
  ∑ i, X i * jackEuler i p

private theorem sum_pairs_as_iterated {n : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin n → Fin n → A) :
    (∑ ij ∈ circularPairs n, f ij.1 ij.2) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  rw [circularPairs, sum_filter, ← univ_product_univ, sum_product]

private theorem sum_circularPairs_X_add (n : ℕ) :
    (∑ ij ∈ circularPairs n, ((X ij.1 + X ij.2) : JackPolynomial n)) =
      C ((n - 1 : ℕ) : ℝ) * jackP1 n := by
  rw [sum_add_distrib,
    sum_pairs_as_iterated (fun i _ => (X i : JackPolynomial n)),
    sum_pairs_as_iterated (fun _ j => (X j : JackPolynomial n)),
    sum_comm (s := univ) (t := univ) (f := fun i j : Fin n => if i < j then (X j : JackPolynomial n) else 0)]
  simp_rw [← sum_filter]
  have hi (i : Fin n) : univ.filter (fun j : Fin n => i < j) = Ioi i := by
    ext j
    simp
  have hj (i : Fin n) : univ.filter (fun j : Fin n => j < i) = Iio i := by
    ext j
    simp
  simp only [hi, hj, sum_const, Fin.card_Ioi, Fin.card_Iio, jackP1, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← add_nsmul, show (n - 1 - i.val) + i.val = n - 1 by omega, nsmul_eq_mul, map_natCast]

private theorem pderiv_jackP1 {n : ℕ} (i : Fin n) :
    pderiv i (jackP1 n) = 1 := by
  simp [jackP1, map_sum, pderiv_X, Pi.single_apply]

private theorem jackEuler_p1_mul {n : ℕ} (i : Fin n) (p : JackPolynomial n) :
    jackEuler i (jackP1 n * p) = jackP1 n * jackEuler i p + X i * p := by
  simp only [jackEuler, pderiv_mul, pderiv_jackP1]
  ring

private theorem jackEuler_X_mul {n : ℕ} (i : Fin n) (p : JackPolynomial n) :
    jackEuler i (X i * p) = X i * jackEuler i p + X i * p := by
  simp only [jackEuler, pderiv_mul, pderiv_X_self]
  ring

private theorem clearedCircularJackOperator_C_mul {n : ℕ} (θ a : ℝ) (p : JackPolynomial n) :
    clearedCircularJackOperator θ (C a * p) = C a * clearedCircularJackOperator θ p := by
  unfold clearedCircularJackOperator
  simp_rw [jackEuler_C_mul, ← mul_sub]
  have h (k : JackPolynomial n) (q : JackPolynomial n) : k * (C a * q) = C a * (k * q) := by ring
  simp_rw [mul_assoc, h, ← mul_sum]
  ring

private theorem jackEuler_add {n : ℕ} (i : Fin n) (p q : JackPolynomial n) :
    jackEuler i (p + q) = jackEuler i p + jackEuler i q := by
  simp only [jackEuler, map_add, mul_add]

private theorem clearedCircularJackOperator_add {n : ℕ} (θ : ℝ) (p q : JackPolynomial n) :
    clearedCircularJackOperator θ (p + q) =
      clearedCircularJackOperator θ p + clearedCircularJackOperator θ q := by
  unfold clearedCircularJackOperator
  simp_rw [jackEuler_add, add_sub_add_comm, mul_add, sum_add_distrib]
  ring

private theorem clearedCircularJackOperator_sum {n : ℕ} {ι : Type*} (θ : ℝ)
    (s : Finset ι) (p : ι → JackPolynomial n) :
    clearedCircularJackOperator θ (∑ i ∈ s, p i) =
      ∑ i ∈ s, clearedCircularJackOperator θ (p i) := by
  induction s using Finset.induction_on with
  | empty => simp [clearedCircularJackOperator, jackEuler]
  | insert i s hi ih => simp [sum_insert hi, clearedCircularJackOperator_add, ih]

private theorem clearedCircularJackOperator_p1_mul {n : ℕ} (θ : ℝ) (p : JackPolynomial n) :
    clearedCircularJackOperator θ (jackP1 n * p) =
      jackP1 n * clearedCircularJackOperator θ p +
        circularVandermonde n *
          (C (2 : ℝ) * jackE2 p + C (1 + θ * ((n - 1 : ℕ) : ℝ)) * (jackP1 n * p)) := by
  have hrow (i : Fin n) :
      jackEuler i (jackEuler i (jackP1 n * p)) =
        jackP1 n * jackEuler i (jackEuler i p) +
          (C (2 : ℝ) * (X i * jackEuler i p) + X i * p) := by
    rw [jackEuler_p1_mul, jackEuler_add, jackEuler_p1_mul, jackEuler_X_mul]
    rw [map_ofNat]
    ring
  have hs :
      (∑ i : Fin n, jackEuler i (jackEuler i (jackP1 n * p))) =
        jackP1 n * (∑ i : Fin n, jackEuler i (jackEuler i p)) +
          (C (2 : ℝ) * jackE2 p + jackP1 n * p) := by
    simp_rw [hrow, sum_add_distrib, ← mul_sum, ← sum_mul, jackE2, jackP1]
  have hp (ij : Fin n × Fin n) (hij : ij ∈ circularPairs n) :
      (∏ kl ∈ (circularPairs n).erase ij, (X kl.1 - X kl.2)) *
        (X ij.1 + X ij.2) * (jackEuler ij.1 (jackP1 n * p) - jackEuler ij.2 (jackP1 n * p)) =
        jackP1 n * ((∏ kl ∈ (circularPairs n).erase ij, (X kl.1 - X kl.2)) *
          (X ij.1 + X ij.2) * (jackEuler ij.1 p - jackEuler ij.2 p)) +
        circularVandermonde n * ((X ij.1 + X ij.2) * p) := by
    rw [jackEuler_p1_mul, jackEuler_p1_mul, circularVandermonde,
      ← prod_erase_mul (circularPairs n) (fun kl => X kl.1 - X kl.2) hij]
    ring
  unfold clearedCircularJackOperator
  rw [hs, sum_congr rfl hp, sum_add_distrib]
  simp only [← mul_sum, ← sum_mul, sum_circularPairs_X_add, map_add, map_mul, map_one]
  ring

private theorem pairSum_raise {n : ℕ} (top : Signature n) (i : Fin n) (hi : top.CanRaise i) :
    (∑ j : Fin n, ∑ k : Fin n, if j < k then
      ((top.raise i hi).val j : ℝ) - (top.raise i hi).val k else 0) =
      (∑ j : Fin n, ∑ k : Fin n, if j < k then (top.val j : ℝ) - top.val k else 0) +
        (((n - 1 : ℕ) : ℝ) - 2 * (i.val : ℝ)) := by
  have hf (j : Fin n) : ((top.raise i hi).val j : ℝ) =
      (top.val j : ℝ) + if j = i then 1 else 0 := by
    rw [Signature.raise_val]
    split_ifs <;> norm_cast
  have hterm (j k : Fin n) :
      (if j < k then ((top.raise i hi).val j : ℝ) - (top.raise i hi).val k else 0) =
        (if j < k then (top.val j : ℝ) - top.val k else 0) +
        ((if j < k then (if j = i then (1 : ℝ) else 0) else 0) -
        (if j < k then (if k = i then (1 : ℝ) else 0) else 0)) := by
    rw [hf j, hf k]
    by_cases hjk : j < k <;> simp only [hjk, ite_true, ite_false] <;> ring
  simp_rw [hterm, sum_add_distrib]
  congr 1
  simp_rw [sum_sub_distrib]
  have ha (j : Fin n) : (∑ k : Fin n, if j < k then (if j = i then (1 : ℝ) else 0) else 0) =
      if j = i then ((n - 1 - i.val : ℕ) : ℝ) else 0 := by
    by_cases hji : j = i
    · subst j
      simp only [ite_true, ← sum_filter]
      rw [show univ.filter (fun k : Fin n => i < k) = Ioi i by ext k; simp, sum_const, Fin.card_Ioi]
      simp
    · simp [hji]
  rw [sum_congr rfl (fun j _ => ha j), sum_ite_eq', ite_eq_left (mem_univ i)]
  have hb (j : Fin n) : (∑ k : Fin n, if j < k then (if k = i then (1 : ℝ) else 0) else 0) =
      if j < i then 1 else 0 := by
    rw [sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [sum_congr rfl (fun j _ => hb j), ← sum_filter]
  rw [show univ.filter (fun j : Fin n => j < i) = Iio i by ext j; simp, sum_const, Fin.card_Iio]
  rw [nsmul_eq_mul, mul_one, Nat.cast_sub (show i.val ≤ n - 1 by omega)]
  ring

theorem jackCircularEigenvalue_raise {n : ℕ} (θ : ℝ)
    (top : Signature n) (i : Fin n) (hi : top.CanRaise i) :
    jackCircularEigenvalue θ (top.raise i hi) =
      jackCircularEigenvalue θ top + 2 * (top.val i : ℝ) + 1 +
        θ * (((n - 1 : ℕ) : ℝ) - 2 * (i.val : ℝ)) := by
  unfold jackCircularEigenvalue
  have h (j : Fin n) : ((top.raise i hi).val j : ℝ) ^ 2 =
      (top.val j : ℝ) ^ 2 + if j = i then 2 * (top.val i : ℝ) + 1 else 0 := by
    rw [Signature.raise_val]
    split_ifs with hji
    · subst j
      push_cast
      ring
    · simp only [add_zero]
  simp_rw [h, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ i), pairSum_raise top i hi]
  ring

/-- One-box formula for the raising first-order differential operator. -/
theorem jackE2_jackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (top : Signature n) :
    jackE2 (jackPolynomial θ hθ top) =
      ∑ i : top.RaiseIndex, C (((top.val i.val : ℝ) - θ * i.val.val) *
        oneBoxHookProduct θ top i.val) * jackPolynomial θ hθ i.raised := by
  let P := jackPolynomial θ hθ top
  let e := jackCircularEigenvalue θ top
  have hp : jackP1 n * P =
      ∑ i : top.RaiseIndex, C (oneBoxHookProduct θ top i.val) * jackPolynomial θ hθ i.raised :=
    jackPolynomial_pieri_oneBox θ hθ top
  have hC := clearedCircularJackOperator_p1_mul θ P
  rw [show clearedCircularJackOperator θ P = circularVandermonde n * C e * P from
    clearedCircularJackOperator_jackPolynomial hθ top] at hC
  have he : clearedCircularJackOperator θ (jackP1 n * P) =
      circularVandermonde n * ∑ i : top.RaiseIndex,
        C (oneBoxHookProduct θ top i.val * jackCircularEigenvalue θ i.raised) *
          jackPolynomial θ hθ i.raised := by
    rw [hp, clearedCircularJackOperator_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [clearedCircularJackOperator_C_mul, clearedCircularJackOperator_jackPolynomial, map_mul]
    ring
  rw [he] at hC
  have hC' : (∑ i : top.RaiseIndex, C (oneBoxHookProduct θ top i.val *
        jackCircularEigenvalue θ i.raised) * jackPolynomial θ hθ i.raised) =
      C (e + (1 + θ * ((n - 1 : ℕ) : ℝ))) * (jackP1 n * P) +
        C (2 : ℝ) * jackE2 P := by
    apply mul_left_cancel₀ (circularVandermonde_ne_zero n)
    rw [hC]
    simp only [map_add]
    ring
  rw [hp, mul_sum] at hC'
  apply mul_left_cancel₀ (show C (2 : ℝ) ≠ (0 : JackPolynomial n) by simp)
  have hdiff := (eq_sub_of_add_eq' hC'.symm)
  change C (2 : ℝ) * jackE2 P = _
  rw [mul_sum, hdiff, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Signature.RaiseIndex.raised, jackCircularEigenvalue_raise]
  simp only [e, map_add, map_mul, map_sub, mul_add, sub_mul, add_mul]
  ring

end

end CircJacMoments
