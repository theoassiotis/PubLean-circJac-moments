module

public import CircJacMoments.Targets
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators

/-! Equation (41) of Section 5, using the corrected Jack parameter
`α = 2 / β`. -/

@[expose] public section

noncomputable section

open scoped BigOperators Polynomial

namespace CircJacMoments

/-- The unit-step forward difference at zero of a monic polynomial of
degree `r` is `r!`. -/
theorem sum_forwardDifference_eval_monic {r : ℕ} {P : ℝ[X]}
    (hP : P.Monic) (hr : P.natDegree = r) :
    (∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - k) *
      (r.choose k : ℝ) * P.eval (k : ℝ)) = (r.factorial : ℝ) := by
  have h := congrFun P.fwdDiff_iter_degree_eq_factorial (0 : ℝ)
  rw [hr, fwdDiff_iter_eq_sum_shift] at h
  simpa [hP.leadingCoeff, zsmul_eq_mul, nsmul_eq_mul] using h

/-- The alternating finite sum of the monic product over the boxes of a
partition, with a general real Jack parameter. -/
theorem sum_forwardDifference_laguerreBoxProduct {r : ℕ}
    (p : Nat.Partition r) (α : ℝ) :
    let κ := YoungDiagram.ofPartition p
    (∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - k) *
      (r.choose k : ℝ) * ∏ b ∈ κ.cells, (α * (b.2 : ℝ) + (k : ℝ) - b.1)) =
      (r.factorial : ℝ) := by
  let κ := YoungDiagram.ofPartition p
  let P : ℝ[X] := ∏ b ∈ κ.cells, (Polynomial.X + Polynomial.C (α * (b.2 : ℝ) - b.1))
  have hm : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_add_C _
  have hd : P.natDegree = r := by
    unfold P
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_add_C _)]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact YoungDiagram.card_ofPartition p
  have heval (k : ℕ) : P.eval (k : ℝ) =
      ∏ b ∈ κ.cells, (α * (b.2 : ℝ) + (k : ℝ) - b.1) := by
    unfold P
    rw [Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro b _
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  simpa only [heval, κ] using sum_forwardDifference_eval_monic hm hd

/-- The corrected form of (41), including the empty partition `r = 0`. -/
theorem laguerre_box_finiteDifference {r : ℕ} (p : Nat.Partition r) (β : ℝ) :
    let κ := YoungDiagram.ofPartition p
    (1 / (r.factorial : ℝ)) * ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - k) *
      (r.choose k : ℝ) * ∏ b ∈ κ.cells, ((2 / β) * (b.2 : ℝ) + (k : ℝ) - b.1) = 1 := by
  dsimp only
  rw [sum_forwardDifference_laguerreBoxProduct p (2 / β)]
  have hfac : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp

end CircJacMoments

end
