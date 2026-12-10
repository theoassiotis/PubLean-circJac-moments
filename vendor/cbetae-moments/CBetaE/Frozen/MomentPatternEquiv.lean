/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Documentation comments adjusted for this distribution. Executable mathematical content is preserved. -/

public import CBetaE.MomentConstraints

/-! Equivalence of the constrained moment-pattern spaces. -/

@[expose] public section

namespace CBetaE

/-- The full moment-pattern equivalence, including every row-sum constraint. -/
def momentPatternEquiv (N k q : ℕ) : JPattern N k q ≃ IPattern N k q :=
  (rectangularEquivPaired N (k * q)).subtypeEquiv fun a => by
    have h := a.toPaired.constraints_iff (k := k) (q := q)
    rw [a.toPaired_toRectangular] at h
    exact h

end CBetaE

end
