module

public import CircJacMoments.JackNormalizedLowering
import Mathlib.Order.Interval.Finset.Fin
import CBetaE.EulerPairSums

/-! The polynomial Laguerre differential operator, obtained by commuting
the degree-preserving Jack operator with translation differentiation. -/

@[expose] public section

open CBetaE Finset MvPolynomial
open scoped BigOperators Classical

namespace CircJacMoments

noncomputable section

theorem jackE0_add {n : ℕ} (p q : JackPolynomial n) :
    jackE0 (p + q) = jackE0 p + jackE0 q := by
  simp only [jackE0, map_add, sum_add_distrib]

theorem jackE0_sub {n : ℕ} (p q : JackPolynomial n) :
    jackE0 (p - q) = jackE0 p - jackE0 q := by
  simp only [jackE0, map_sub, sum_sub_distrib]

theorem jackE0_mul {n : ℕ} (p q : JackPolynomial n) :
    jackE0 (p * q) = jackE0 p * q + p * jackE0 q := by
  simp only [jackE0, pderiv_mul, sum_add_distrib, sum_mul, mul_sum]

theorem jackE0_X {n : ℕ} (i : Fin n) : jackE0 (X i : JackPolynomial n) = 1 := by
  simp [jackE0, pderiv_X, Pi.single_apply]

theorem jackE0_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → JackPolynomial n) :
    jackE0 (∑ i ∈ s, f i) = ∑ i ∈ s, jackE0 (f i) := by
  unfold jackE0
  simp_rw [map_sum]
  rw [sum_comm]

theorem jackE0_pderiv {n : ℕ} (p : JackPolynomial n) (i : Fin n) :
    jackE0 (pderiv i p) = pderiv i (jackE0 p) := by
  simp only [jackE0, map_sum]
  exact sum_congr rfl fun j _ => pderiv_comm j i p

private theorem jackE0_jackEuler {n : ℕ} (p : JackPolynomial n) (i : Fin n) :
    jackE0 (jackEuler i p) = jackEuler i (jackE0 p) + pderiv i p := by
  rw [jackEuler, jackE0_mul, jackE0_X, one_mul, jackE0_pderiv, add_comm]
  rfl

theorem jackE0_isSymmetric {n : ℕ} {p : JackPolynomial n} (hp : p.IsSymmetric) :
    (jackE0 p).IsSymmetric := by
  intro e
  simp only [jackE0, map_sum, ← pderiv_rename e.injective, hp e]
  exact Equiv.sum_comp e (fun i => pderiv i p)

/-- The degree-one lowering part of the Laguerre generator. -/
def jackD1 {n : ℕ} (θ : ℝ) (p : symmetricSubalgebra (Fin n) ℝ) : JackPolynomial n :=
  (∑ i, X i * pderiv i (pderiv i p.val)) + C (2 * θ) *
    ∑ ij : {ij // ij ∈ circularPairs n}, circularJackPairQuotient p ij

def jackD2Pair {n : ℕ} (p : symmetricSubalgebra (Fin n) ℝ)
    (ij : {ij // ij ∈ circularPairs n}) : JackPolynomial n :=
  X ij.val.1 * circularJackPairQuotient p ij + jackEuler ij.val.2 p.val

private theorem X_sub_X_mul_jackD2Pair {n : ℕ} (p : symmetricSubalgebra (Fin n) ℝ)
    (ij : {ij // ij ∈ circularPairs n}) :
    (X ij.val.1 - X ij.val.2) * jackD2Pair p ij =
      X ij.val.1 * jackEuler ij.val.1 p.val - X ij.val.2 * jackEuler ij.val.2 p.val := by
  unfold jackD2Pair
  rw [mul_add, mul_left_comm _ (X ij.val.1), ← circularJackPairQuotient_spec]
  ring

/-- The homogeneous Jack operator in the ordinary derivation coordinates. -/
def jackD2 {n : ℕ} (θ : ℝ) (p : symmetricSubalgebra (Fin n) ℝ) : JackPolynomial n :=
  (∑ i, X i ^ 2 * pderiv i (pderiv i p.val)) + C (2 * θ) *
    ∑ ij : {ij // ij ∈ circularPairs n}, jackD2Pair p ij

private theorem jackE0_gap {n : ℕ} (i j : Fin n) :
    jackE0 ((X i - X j) : JackPolynomial n) = 0 := by
  rw [jackE0_sub, jackE0_X, jackE0_X, sub_self]

private theorem jackE0_X_jackEuler {n : ℕ} (p : JackPolynomial n) (i : Fin n) :
    jackE0 (X i * jackEuler i p) =
      X i * jackEuler i (jackE0 p) + 2 * jackEuler i p := by
  rw [jackE0_mul, jackE0_X, one_mul, jackE0_jackEuler]
  rw [mul_add, show X i * pderiv i p = jackEuler i p from rfl]
  ring

private theorem jackE0_jackD2Pair {n : ℕ} (p : symmetricSubalgebra (Fin n) ℝ)
    (ij : {ij // ij ∈ circularPairs n}) :
    jackE0 (jackD2Pair p ij) =
      jackD2Pair ⟨jackE0 p.val, jackE0_isSymmetric p.property⟩ ij + 2 * circularJackPairQuotient p ij := by
  let i := ij.val.1
  let j := ij.val.2
  have hij : i ≠ j := (Finset.mem_filter.mp ij.property).2.ne
  apply mul_left_cancel₀ (sub_ne_zero.mpr (fun h => hij (MvPolynomial.X_injective h)) :
    (X i - X j : JackPolynomial n) ≠ 0)
  have h := congrArg jackE0 (X_sub_X_mul_jackD2Pair p ij)
  change jackE0 ((X i - X j) * jackD2Pair p ij) = _ at h
  rw [jackE0_mul, jackE0_gap, zero_mul, zero_add, jackE0_sub,
    jackE0_X_jackEuler, jackE0_X_jackEuler] at h
  rw [h, mul_add, X_sub_X_mul_jackD2Pair, mul_left_comm _ 2, ← circularJackPairQuotient_spec]
  ring

/-- The Jack commutator `[E₀,D₂]=2D₁` on actual symmetric polynomials. -/
theorem jackE0_jackD2 {n : ℕ} (θ : ℝ) (p : symmetricSubalgebra (Fin n) ℝ) :
    jackE0 (jackD2 θ p) =
      jackD2 θ ⟨jackE0 p.val, jackE0_isSymmetric p.property⟩ + 2 * jackD1 θ p := by
  have hrow (i : Fin n) :
      jackE0 (X i ^ 2 * pderiv i (pderiv i p.val)) =
        X i ^ 2 * pderiv i (pderiv i (jackE0 p.val)) +
          2 * (X i * pderiv i (pderiv i p.val)) := by
    simp only [pow_two, jackE0_mul, jackE0_X, one_mul, mul_one, jackE0_pderiv]
    ring
  simp only [jackD2, jackD1, jackE0_add, jackE0_C_mul, jackE0_sum, hrow, jackE0_jackD2Pair,
    sum_add_distrib, ← mul_sum]
  ring

private theorem jackEuler_jackEuler {n : ℕ} (p : JackPolynomial n) (i : Fin n) :
    jackEuler i (jackEuler i p) =
      X i ^ 2 * pderiv i (pderiv i p) + jackEuler i p := by
  simp only [jackEuler, pderiv_mul, pderiv_X_self]
  ring

private theorem two_mul_jackD2Pair {n : ℕ} (p : symmetricSubalgebra (Fin n) ℝ)
    (ij : {ij // ij ∈ circularPairs n}) :
    2 * jackD2Pair p ij =
      (X ij.val.1 + X ij.val.2) * circularJackPairQuotient p ij +
        (jackEuler ij.val.1 p.val + jackEuler ij.val.2 p.val) := by
  unfold jackD2Pair
  have h := circularJackPairQuotient_spec p ij
  linear_combination -h

private theorem sum_circularPairs_coords {n : ℕ} {A : Type*} [AddCommMonoid A] (f : Fin n → A) :
    (∑ ij : {ij // ij ∈ circularPairs n}, (f ij.val.1 + f ij.val.2)) = (n - 1) • ∑ i, f i := by
  have hco : (∑ ij : {ij // ij ∈ circularPairs n}, (f ij.val.1 + f ij.val.2)) =
      ∑ ij ∈ circularPairs n, (f ij.1 + f ij.2) :=
    Finset.sum_coe_sort (circularPairs n) (fun ij => f ij.1 + f ij.2)
  rw [hco]
  have h (g : Fin n → Fin n → A) :
      (∑ ij ∈ circularPairs n, g ij.1 ij.2) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0 := by
    rw [circularPairs, sum_filter, ← univ_product_univ, sum_product]
  rw [sum_add_distrib, h (fun i _ => f i), h (fun _ j => f j),
    sum_comm (s := univ) (t := univ) (f := fun i j : Fin n => if i < j then f j else 0)]
  simp_rw [← sum_filter]
  have hi (i : Fin n) : univ.filter (fun j : Fin n => i < j) = Ioi i := by ext j; simp
  have hj (i : Fin n) : univ.filter (fun j : Fin n => j < i) = Iio i := by ext j; simp
  simp only [hi, hj, sum_const, Fin.card_Ioi, Fin.card_Iio]
  rw [← sum_add_distrib]
  simp_rw [← add_nsmul, show ∀ i : Fin n, n - 1 - i.val + i.val = n - 1 by intro i; omega, smul_sum]

private theorem jackD2_eq_circular {n : ℕ} (θ : ℝ) (p : symmetricSubalgebra (Fin n) ℝ) :
    jackD2 θ p = circularJackOperator θ p +
      C (θ * ((n - 1 : ℕ) : ℝ) - 1) * ∑ i, jackEuler i p.val := by
  unfold jackD2 circularJackOperator
  simp only [jackEuler_jackEuler, sum_add_distrib, map_sub, map_mul, map_one]
  have h : 2 * (∑ ij : {ij // ij ∈ circularPairs n}, jackD2Pair p ij) =
      (∑ ij : {ij // ij ∈ circularPairs n},
        (X ij.val.1 + X ij.val.2) * circularJackPairQuotient p ij) +
      C ((n - 1 : ℕ) : ℝ) * ∑ i, jackEuler i p.val := by
    rw [mul_sum]
    simp_rw [two_mul_jackD2Pair]
    rw [sum_add_distrib, sum_circularPairs_coords (fun i => jackEuler i p.val),
      nsmul_eq_mul, map_natCast]
  rw [show (C (2 : ℝ) : JackPolynomial n) = 2 from map_ofNat _ _,
    mul_comm (2 : JackPolynomial n) (C θ), mul_assoc, h]
  ring

theorem jackD2_normalizedJackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (top : Signature n) :
    jackD2 θ ⟨normalizedJackPolynomial θ hθ top, by
        intro e
        simp only [normalizedJackPolynomial, map_mul, rename_C, isSymmetric_jackPolynomial hθ top e]⟩ =
      C (jackCircularEigenvalue θ top + (θ * ((n - 1 : ℕ) : ℝ) - 1) * (rowSum top.val : ℝ)) *
        normalizedJackPolynomial θ hθ top := by
  let p := symmetricJackPolynomial θ hθ top
  let c := (jackPrincipalSignature θ top)⁻¹
  let q : symmetricSubalgebra (Fin n) ℝ := ⟨C c * p.val, by
    intro e
    simp only [map_mul, rename_C, p.property e]⟩
  have hq (ij : {ij // ij ∈ circularPairs n}) :
      circularJackPairQuotient q ij = C c * circularJackPairQuotient p ij := by
    symm
    apply circularJackPairQuotient_unique q ij
    show jackEuler ij.val.1 (C c * p.val) - jackEuler ij.val.2 (C c * p.val) = _
    rw [jackEuler_C_mul, jackEuler_C_mul, ← mul_sub, circularJackPairQuotient_spec]
    ring
  have hC : circularJackOperator θ q = C c * circularJackOperator θ p := by
    unfold circularJackOperator
    change (∑ i, jackEuler i (jackEuler i (C c * p.val))) + _ = _
    simp_rw [jackEuler_C_mul, hq]
    simp_rw [mul_left_comm _ (C c), ← mul_sum]
    ring
  change jackD2 θ q = _ * (C c * p.val)
  rw [jackD2_eq_circular, hC, circularJackOperator_jackPolynomial]
  change C c * _ + (_ * ∑ i, jackEuler i (C c * p.val)) = _
  simp_rw [jackEuler_C_mul, ← mul_sum]
  have hEuler : (∑ i, jackEuler i p.val) = C (rowSum top.val : ℝ) * p.val :=
    sum_jackEuler_source hθ top
  rw [hEuler]
  simp only [p, symmetricJackPolynomial, map_add, map_mul, map_sub, map_one]
  ring


private theorem circularJackPairQuotient_add {n : ℕ} (p q : symmetricSubalgebra (Fin n) ℝ)
    (ij : {ij // ij ∈ circularPairs n}) :
    circularJackPairQuotient (p + q) ij = circularJackPairQuotient p ij + circularJackPairQuotient q ij := by
  symm
  apply circularJackPairQuotient_unique
  have h (i : Fin n) : jackEuler i (p.val + q.val) = jackEuler i p.val + jackEuler i q.val := by
    simp [jackEuler, mul_add]
  change jackEuler ij.val.1 (p.val + q.val) - jackEuler ij.val.2 (p.val + q.val) = _
  rw [h, h, mul_add, ← circularJackPairQuotient_spec p ij, ← circularJackPairQuotient_spec q ij]
  ring

private theorem circularJackPairQuotient_smul {n : ℕ} (c : ℝ) (p : symmetricSubalgebra (Fin n) ℝ)
    (ij : {ij // ij ∈ circularPairs n}) :
    circularJackPairQuotient (c • p) ij = C c * circularJackPairQuotient p ij := by
  symm
  apply circularJackPairQuotient_unique
  change jackEuler ij.val.1 (c • p.val) - jackEuler ij.val.2 (c • p.val) = _
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, jackEuler_C_mul]
  rw [← mul_sub, circularJackPairQuotient_spec]
  ring

private def jackD2LinearMap {n : ℕ} (θ : ℝ) :
    symmetricSubalgebra (Fin n) ℝ →ₗ[ℝ] JackPolynomial n where
  toFun := jackD2 θ
  map_add' p q := by
    simp only [jackD2, jackD2Pair, circularJackPairQuotient_add, Subalgebra.coe_add,
      map_add, mul_add, sum_add_distrib, jackEuler]
    ring
  map_smul' c p := by
    have hv : (c • p).val = C c * p.val := by
      change c • p.val = _
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    change jackD2 θ (c • p) = c • jackD2 θ p
    rw [show c • jackD2 θ p = C c * jackD2 θ p by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]]
    simp only [jackD2, jackD2Pair, circularJackPairQuotient_smul, hv, pderiv_C_mul, jackEuler_C_mul]
    simp_rw [mul_left_comm _ (C c), ← mul_add, ← mul_sum]
    ring

def symmetricNormalizedJackPolynomial {n : ℕ} (θ : ℝ) (hθ : 0 < θ) (top : Signature n) :
    symmetricSubalgebra (Fin n) ℝ :=
  ⟨normalizedJackPolynomial θ hθ top, fun e => by
    simp only [normalizedJackPolynomial, map_mul, rename_C, isSymmetric_jackPolynomial hθ top e]⟩

def jackD2Eigenvalue {n : ℕ} (θ : ℝ) (top : Signature n) : ℝ :=
  jackCircularEigenvalue θ top + (θ * ((n - 1 : ℕ) : ℝ) - 1) * (rowSum top.val : ℝ)

private theorem jackD2Eigenvalue_lower {n : ℕ} (θ : ℝ) (top : Signature n) (k : top.LowerIndex) :
    jackD2Eigenvalue θ top - jackD2Eigenvalue θ (top.lower k.val k.property) =
      2 * (signatureSpectralNode θ top k.val - 1) := by
  have hr := jackCircularEigenvalue_raise θ (top.lower k.val k.property) k.val
    (top.canRaise_lower k.val k.property)
  rw [Signature.raise_lower, Signature.lower_val, ite_eq_left rfl,
    Nat.cast_sub (Nat.one_le_of_lt k.property.1)] at hr
  have ht := congrArg (fun m : ℕ => (m : ℝ)) (top.rowSum_lower_add_one k.val k.property)
  push_cast at ht
  have hfin : k.val.val ≤ n - 1 := by have := k.val.isLt; omega
  rw [jackD2Eigenvalue, jackD2Eigenvalue, hr, ← ht, signatureSpectralNode, Nat.cast_sub hfin]
  ring

/-- The commutator identifies the exact degree-lowering coefficients of D₁. -/
theorem jackD1_normalizedJackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) :
    jackD1 θ (symmetricNormalizedJackPolynomial θ hθ top) =
      ∑ k : top.LowerIndex,
        C (jackSpectralLoweringWeight θ top k.val * (signatureSpectralNode θ top k.val - 1)) *
          normalizedJackPolynomial θ hθ (top.lower k.val k.property) := by
  let q := symmetricNormalizedJackPolynomial θ hθ top
  let P (k : top.LowerIndex) := symmetricNormalizedJackPolynomial θ hθ (top.lower k.val k.property)
  let b (k : top.LowerIndex) := jackSpectralLoweringWeight θ top k.val
  have hq : jackD2 θ q = C (jackD2Eigenvalue θ top) * q.val :=
    jackD2_normalizedJackPolynomial hθ top
  have hP (k : top.LowerIndex) :
      jackD2 θ (P k) = C (jackD2Eigenvalue θ (top.lower k.val k.property)) * (P k).val :=
    jackD2_normalizedJackPolynomial hθ _
  have hE : jackE0 q.val = ∑ k : top.LowerIndex, C (b k) * (P k).val :=
    jackE0_normalizedJackPolynomial hθ top
  have heq : (⟨jackE0 q.val, jackE0_isSymmetric q.property⟩ : symmetricSubalgebra (Fin n) ℝ) =
      ∑ k : top.LowerIndex, b k • P k := by
    apply Subtype.ext
    change jackE0 q.val = (symmetricSubalgebra (Fin n) ℝ).val (∑ k : top.LowerIndex, b k • P k)
    rw [map_sum]
    simp only [Algebra.smul_def]
    exact hE
  have hh : jackD2 θ ⟨jackE0 q.val, jackE0_isSymmetric q.property⟩ =
      ∑ k : top.LowerIndex, C (b k) * jackD2 θ (P k) := by
    change jackD2LinearMap θ _ = _
    rw [heq, map_sum]
    apply sum_congr rfl
    intro k _
    rw [map_smul]
    change b k • jackD2 θ (P k) = _
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hc := jackE0_jackD2 θ q
  rw [hq, jackE0_C_mul, hh, hE, mul_sum] at hc
  simp_rw [hP] at hc
  have hdiff := eq_sub_of_add_eq' hc.symm
  change jackD1 θ q = ∑ k : top.LowerIndex,
    C (b k * (signatureSpectralNode θ top k.val - 1)) * (P k).val
  apply mul_left_cancel₀ (show (2 : JackPolynomial n) ≠ 0 by norm_num)
  rw [hdiff, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro k _
  have ht := jackD2Eigenvalue_lower θ top k
  calc
    _ = C (b k * (jackD2Eigenvalue θ top -
        jackD2Eigenvalue θ (top.lower k.val k.property))) * (P k).val := by
      simp only [map_mul, map_sub]
      ring
    _ = _ := by rw [ht]; simp only [map_mul, map_ofNat]; ring


end

end CircJacMoments
