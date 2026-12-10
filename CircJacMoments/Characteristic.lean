module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

open scoped BigOperators

namespace CircJacMoments

noncomputable section

abbrev Tuple (N : ℕ) := Fin N → ℝ

def pairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

theorem prod_pairs_mul {N : ℕ} (a : Fin N → ℝ) :
    (∏ ij ∈ pairs N, a ij.1 * a ij.2) = ∏ i, a i ^ (N - 1) := by
  classical
  rw [pairs, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  have point (i j : Fin N) :
      (if i < j then a i * a j else 1) =
        (if i < j then a i else 1) * (if i < j then a j else 1) := by
    split <;> simp_all
  simp_rw [point, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j => if i < j then a j else 1)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  have split (j : Fin N) :
      (if i < j then a i else 1) * (if j < i then a i else 1) =
        if j ≠ i then a i else 1 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne']
    · simp
    · simp [h, h.not_gt, h.ne]
  simp_rw [split]
  have hfilter : (Finset.univ.filter fun j : Fin N => j ≠ i) = Finset.univ.erase i := by
    ext j
    simp
  rw [← Finset.prod_filter, hfilter, Finset.prod_const]
  simp

def trace {N : ℕ} (x : Tuple N) : ℝ := ∑ j, x j

def anglePoint (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

def circularCharacteristic {N : ℕ} (θ : Tuple N) (u : ℝ) : ℂ :=
  ∏ j, (1 - anglePoint (u - θ j))

/-- The real phase convention of (1), with the sign of the `Nu` term corrected. -/
def realCharacteristic {N : ℕ} (θ : Tuple N) (u : ℝ) : ℝ :=
  ∏ j, (2 * Real.sin ((u - θ j) / 2))

def circleBox (N : ℕ) : Set (Tuple N) :=
  {θ | ∀ j, θ j ∈ Set.Ioo 0 (2 * Real.pi)}

end

end CircJacMoments
