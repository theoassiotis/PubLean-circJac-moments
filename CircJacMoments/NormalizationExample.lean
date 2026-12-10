module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace CircJacMoments

/-- The Morris gamma ratio at β = 2 and δ = s = 1, after applying Gamma recurrence
to the two masses. Its cubic growth is the test case for the exponent in (5). -/
theorem morrisRatio_two_one_one (N : ℕ) :
    (∏ j ∈ Finset.range N, ((j : ℚ) + 4) * (j + 3) / ((j : ℚ) + 2) ^ 2) =
      ((N : ℚ) + 2) ^ 2 * (N + 3) / 12 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [Nat.cast_succ]
    have h : (N : ℚ) + 2 ≠ 0 := by
      exact_mod_cast (show N + 2 ≠ 0 by omega)
    field_simp [h]
    ring

end CircJacMoments
