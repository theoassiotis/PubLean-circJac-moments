module

public import CircJacMoments.Cayley
public import CircJacMoments.Ensembles
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Choose.Cast

/-! The unnormalised density and the characteristic-polynomial tilt in Proposition 2.2. -/

@[expose] public section

open scoped BigOperators

namespace CircJacMoments

noncomputable section

private theorem pairs_card (N : ℕ) : ((pairs N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have h : (pairs N).card = N.choose 2 := by
    simpa only [pairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
      Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin N)))
  rw [h, Nat.cast_choose_two]

private theorem sqrt_rpow_inv (x a : ℝ) :
    (Real.sqrt (1 + x ^ (2 : ℕ)) ^ a)⁻¹ = (1 + x ^ (2 : ℕ)) ^ (-a / 2) := by
  rw [← Real.rpow_neg (Real.sqrt_nonneg _) a, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + x ^ (2 : ℕ))]
  congr 1
  ring

private theorem pairWeight_cayley (β x y : ℝ) :
    ‖anglePoint (cayleyAngle x) - anglePoint (cayleyAngle y)‖ ^ β =
      (2 : ℝ) ^ β * |x - y| ^ β *
        ((1 + x ^ (2 : ℕ)) ^ (-β / 2) * (1 + y ^ (2 : ℕ)) ^ (-β / 2)) := by
  rw [norm_anglePoint_cayley_sub, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow two_pos.le (abs_nonneg _),
    Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    div_eq_mul_inv, mul_inv, sqrt_rpow_inv, sqrt_rpow_inv]

private theorem pairWeights_cayley {N : ℕ} (β : ℝ) (x : Tuple N) :
    (∏ p ∈ pairs N, ‖anglePoint (cayleyAngle (x p.1)) - anglePoint (cayleyAngle (x p.2))‖ ^ β) =
      (2 : ℝ) ^ (β * (N : ℝ) * ((N : ℝ) - 1) / 2) *
        (∏ p ∈ pairs N, |x p.1 - x p.2| ^ β) *
        ∏ i, (1 + x i ^ (2 : ℕ)) ^ (-β * ((N : ℝ) - 1) / 2) := by
  simp_rw [pairWeight_cayley]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib (s := pairs N), Finset.prod_const,
    ← Real.rpow_mul_natCast two_pos.le, pairs_card,
    prod_pairs_mul (fun i : Fin N => (1 + x i ^ (2 : ℕ)) ^ (-β / 2))]
  have hp : β * ((N : ℝ) * ((N : ℝ) - 1) / 2) = β * (N : ℝ) * ((N : ℝ) - 1) / 2 := by ring
  rw [hp]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hN : 1 ≤ N := by have hi := i.isLt; omega
  rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 + x i ^ (2 : ℕ)),
    Nat.cast_sub hN, Nat.cast_one]
  congr 1
  ring

private theorem oneBody_cayley (τ : ℂ) (x : ℝ) :
    (2 * Real.sin (cayleyAngle x / 2)) ^ (2 * τ.re) *
        Real.exp (τ.im * (cayleyAngle x - Real.pi)) * (2 / (1 + x ^ (2 : ℕ))) =
      (2 : ℝ) ^ (2 * τ.re + 1) *
        ((1 + x ^ (2 : ℕ)) ^ (-τ.re - 1) * Real.exp (2 * τ.im * Real.arctan x)) := by
  have hexp : τ.im * (cayleyAngle x - Real.pi) = 2 * τ.im * Real.arctan x := by
    unfold cayleyAngle
    ring
  have hj : 2 / (1 + x ^ (2 : ℕ)) = (2 : ℝ) ^ (1 : ℝ) * (1 + x ^ (2 : ℕ)) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  rw [sin_half_cayleyAngle, mul_one_div, Real.div_rpow two_pos.le (Real.sqrt_nonneg _),
    div_eq_mul_inv, sqrt_rpow_inv, hexp, hj, show -(2 * τ.re) / 2 = -τ.re by ring,
    Real.rpow_add two_pos (2 * τ.re) 1, show -τ.re - 1 = -τ.re + (-1) by ring,
    Real.rpow_add (by positivity : (0 : ℝ) < 1 + x ^ (2 : ℕ)) (-τ.re) (-1)]
  ring

/-- The increasing Cayley substitution transports the circular Jacobi weight
and its product Jacobian to the Hua–Pickrell weight. -/
theorem circularJacobiWeight_cayley {N : ℕ} (β : ℝ) (τ : ℂ) (x : Tuple N) :
    circularJacobiWeight β τ (fun i => cayleyAngle (x i)) *
        (∏ i, 2 / (1 + x i ^ (2 : ℕ))) =
      (2 : ℝ) ^ ((N : ℝ) + β * N * ((N : ℝ) - 1) / 2 + 2 * N * τ.re) *
        huaPickrellWeight β τ x := by
  let circleFactor (i : Fin N) := (2 * Real.sin (cayleyAngle (x i) / 2)) ^ (2 * τ.re) *
    Real.exp (τ.im * (cayleyAngle (x i) - Real.pi))
  let pairFactor (i : Fin N) := (1 + x i ^ (2 : ℕ)) ^ (-β * ((N : ℝ) - 1) / 2)
  let jacobian (i : Fin N) := 2 / (1 + x i ^ (2 : ℕ))
  let lineFactor (i : Fin N) := (1 + x i ^ (2 : ℕ)) ^ (-τ.re - β * ((N : ℝ) - 1) / 2 - 1) *
    Real.exp (2 * τ.im * Real.arctan (x i))
  have hbody : (∏ i, pairFactor i) * ((∏ i, circleFactor i) * ∏ i, jacobian i) =
      (2 : ℝ) ^ ((2 * τ.re + 1) * (N : ℝ)) * ∏ i, lineFactor i := by
    calc
      _ = ∏ i, pairFactor i * (circleFactor i * jacobian i) := by
        simp only [Finset.prod_mul_distrib]
      _ = ∏ i, (2 : ℝ) ^ (2 * τ.re + 1) * lineFactor i := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp [circleFactor, pairFactor, jacobian, lineFactor]
        rw [oneBody_cayley]
        have hexp : -τ.re - β * ((N : ℝ) - 1) / 2 - 1 =
            (-β * ((N : ℝ) - 1) / 2) + (-τ.re - 1) := by ring
        rw [hexp, Real.rpow_add (by positivity : (0 : ℝ) < 1 + x i ^ (2 : ℕ))]
        ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_mul_natCast two_pos.le]
  let vandermonde := ∏ p ∈ pairs N, |x p.1 - x p.2| ^ β
  unfold circularJacobiWeight huaPickrellWeight
  rw [pairWeights_cayley]
  change (2 : ℝ) ^ (β * N * ((N : ℝ) - 1) / 2) * vandermonde * (∏ i, pairFactor i) *
      (∏ i, circleFactor i) * (∏ i, jacobian i) =
    (2 : ℝ) ^ ((N : ℝ) + β * N * ((N : ℝ) - 1) / 2 + 2 * N * τ.re) *
      (vandermonde * ∏ i, lineFactor i)
  calc
    _ = (2 : ℝ) ^ (β * N * ((N : ℝ) - 1) / 2) * vandermonde *
        ((∏ i, pairFactor i) * ((∏ i, circleFactor i) * ∏ i, jacobian i)) := by ring
    _ = ((2 : ℝ) ^ (β * N * ((N : ℝ) - 1) / 2) * (2 : ℝ) ^ ((2 * τ.re + 1) * (N : ℝ))) *
        (vandermonde * ∏ i, lineFactor i) := by rw [hbody]; ring
    _ = _ := by
      rw [← Real.rpow_add two_pos, show β * (N : ℝ) * ((N : ℝ) - 1) / 2 +
        (2 * τ.re + 1) * (N : ℝ) = (N : ℝ) + β * N * ((N : ℝ) - 1) / 2 + 2 * N * τ.re by ring]

private theorem abs_realCharacteristic_zero {N : ℕ} (θ : Tuple N) (hθ : θ ∈ circleBox N) :
    |realCharacteristic θ 0| = ∏ j, (2 * Real.sin (θ j / 2)) := by
  rw [realCharacteristic, Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [zero_sub, neg_div, Real.sin_neg, abs_mul, abs_neg, abs_of_pos two_pos,
    abs_of_pos (sin_half_pos θ hθ j)]

/-- The modulus tilt by `2s` shifts the circular Jacobi parameter by `s`. -/
theorem circularJacobiWeight_tilt {N : ℕ} (β s : ℝ) (δ : ℂ) (θ : Tuple N)
    (hθ : θ ∈ circleBox N) :
    |realCharacteristic θ 0| ^ (2 * s) * circularJacobiWeight β δ θ =
      circularJacobiWeight β ((s : ℂ) + δ) θ := by
  rw [abs_realCharacteristic_zero θ hθ, ← Real.finsetProd_rpow _ _
    (fun i _ => mul_nonneg two_pos.le (sin_half_pos θ hθ i).le)]
  unfold circularJacobiWeight
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
  rw [← mul_assoc, mul_comm (∏ i, (2 * Real.sin (θ i / 2)) ^ (2 * s)), mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [show 2 * (s + δ.re) = 2 * s + 2 * δ.re by ring,
    Real.rpow_add (mul_pos two_pos (sin_half_pos θ hθ i)), mul_assoc]

end

end CircJacMoments
