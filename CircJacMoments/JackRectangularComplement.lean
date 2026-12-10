module

public import CBetaE.JackEvaluation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Fin.Rev

/-! Rectangular complementation of the monic Jack branching sum.
Forrester v1 (4.10) uses the same complementation in the Selberg insertion.
The Gamma-quotient form of the branching factor makes the simultaneous
reversal of the two rows transparent. -/

@[expose] public section

open scoped BigOperators

namespace CBetaE

noncomputable section

/-- Reverse a row and complement its entries in a rectangle of width `q`. -/
def complementRow {n : ℕ} (q : ℕ) (row : Fin n → ℕ) : Fin n → ℕ :=
  fun i => q - row i.rev

theorem complementRow_antitone {n q : ℕ} {row : Fin n → ℕ} (hrow : Antitone row) :
    Antitone (complementRow q row) := by
  intro i j hij
  exact Nat.sub_le_sub_left (hrow (Fin.rev_le_rev.mpr hij)) q

/-- The complement of a nonnegative decreasing signature. -/
def Signature.complement {n : ℕ} (top : Signature n) (q : ℕ) : Signature n :=
  ⟨complementRow q top.val, complementRow_antitone top.property⟩

theorem complementRow_interlaces {n q : ℕ} {μ : Fin n → ℕ} {lam : Fin (n + 1) → ℕ}
    (h : Interlaces μ lam) : Interlaces (complementRow q μ) (complementRow q lam) := by
  intro i
  simp only [complementRow, Fin.rev_succ, Fin.rev_castSucc]
  exact ⟨Nat.sub_le_sub_left (h i.rev).2 q, Nat.sub_le_sub_left (h i.rev).1 q⟩

theorem complementRow_complement {n q : ℕ} {row : Fin n → ℕ} (hrow : ∀ i, row i ≤ q) :
    complementRow q (complementRow q row) = row := by
  ext i
  simp [complementRow, Nat.sub_sub_self (hrow i)]

private def gammaGap (δ x : ℝ) : ℝ := Real.Gamma (x + 1) / Real.Gamma (x + δ)

private theorem rising_eq_gamma_ratio {x : ℝ} (hx : 0 < x) (n : ℕ) :
    rising x n = Real.Gamma (x + n) / Real.Gamma x := by
  induction n with
  | zero => simp [((Real.Gamma_pos_of_pos hx).ne')]
  | succ n ih =>
    rw [rising_eq_prod, Finset.prod_range_succ, ← rising_eq_prod, ih, Nat.cast_succ,
      ← add_assoc, Real.Gamma_add_one (by positivity)]
    ring

private theorem branchFactor_eq_gammaGaps {δ : ℝ} (hδ : 0 < δ) {a b c d s : ℕ}
    (hca : c ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    branchFactor δ a b c d s =
      gammaGap δ ((b : ℝ) - c + δ * s) * gammaGap δ ((a : ℝ) - d + δ * s) /
        (gammaGap δ ((a : ℝ) - c + δ * s) * gammaGap δ ((b : ℝ) - d + δ * s)) := by
  let A : ℝ := (a : ℝ) - c + δ * s
  let B : ℝ := (b : ℝ) - c + δ * s
  let D : ℝ := ((c - d : ℕ) : ℝ)
  have hA : 0 ≤ A := by
    unfold A
    exact add_nonneg (sub_nonneg.mpr (by exact_mod_cast hca)) (by positivity)
  have hB : 0 ≤ B := by
    unfold B
    exact add_nonneg (sub_nonneg.mpr (by exact_mod_cast hcb)) (by positivity)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have ha : (a : ℝ) - d + δ * s = A + D := by
    unfold A D
    rw [Nat.cast_sub hdc]
    ring
  have hb : (b : ℝ) - d + δ * s = B + D := by
    unfold B D
    rw [Nat.cast_sub hdc]
    ring
  rw [ha, hb]
  change (rising (B + δ) (c - d) * rising (A + 1) (c - d)) /
      (rising (B + 1) (c - d) * rising (A + δ) (c - d)) = _
  rw [rising_eq_gamma_ratio (by linarith : 0 < B + δ),
    rising_eq_gamma_ratio (by linarith : 0 < A + 1),
    rising_eq_gamma_ratio (by linarith : 0 < B + 1),
    rising_eq_gamma_ratio (by linarith : 0 < A + δ)]
  unfold gammaGap
  have hΓ {x : ℝ} (hx : 0 < x) : Real.Gamma x ≠ 0 :=
    (Real.Gamma_pos_of_pos hx).ne'
  change (Real.Gamma (B + δ + D) / Real.Gamma (B + δ) *
      (Real.Gamma (A + 1 + D) / Real.Gamma (A + 1))) /
    (Real.Gamma (B + 1 + D) / Real.Gamma (B + 1) *
      (Real.Gamma (A + δ + D) / Real.Gamma (A + δ))) =
    (Real.Gamma (B + 1) / Real.Gamma (B + δ) *
      (Real.Gamma (A + D + 1) / Real.Gamma (A + D + δ))) /
    (Real.Gamma (A + 1) / Real.Gamma (A + δ) *
      (Real.Gamma (B + D + 1) / Real.Gamma (B + D + δ)))
  rw [show B + δ + D = B + D + δ by ring, show A + 1 + D = A + D + 1 by ring,
    show B + 1 + D = B + D + 1 by ring, show A + δ + D = A + D + δ by ring]
  field_simp [hΓ (by linarith : 0 < A + 1), hΓ (by linarith : 0 < A + δ),
    hΓ (by linarith : 0 < B + 1), hΓ (by linarith : 0 < B + δ),
    hΓ (by linarith : 0 < A + D + 1), hΓ (by linarith : 0 < A + D + δ),
    hΓ (by linarith : 0 < B + D + 1), hΓ (by linarith : 0 < B + D + δ)]

private theorem branchFactor_complement {δ : ℝ} (hδ : 0 < δ) {q a b c d s : ℕ}
    (ha : a ≤ q) (hb : b ≤ a) (hc : c ≤ b) (hd : d ≤ c) :
    branchFactor δ (q - d) (q - c) (q - b) (q - a) s = branchFactor δ a b c d s := by
  have hba : b ≤ q := hb.trans ha
  have hca : c ≤ q := hc.trans hba
  have hda : d ≤ q := hd.trans hca
  rw [branchFactor_eq_gammaGaps hδ (Nat.sub_le_sub_left (hd.trans hc) q)
    (Nat.sub_le_sub_left hc q) (Nat.sub_le_sub_left hb q),
    branchFactor_eq_gammaGaps hδ (hc.trans hb) hc hd]
  simp only [Nat.cast_sub hda, Nat.cast_sub hca, Nat.cast_sub hba, Nat.cast_sub ha]
  rw [show (q : ℝ) - c - ((q : ℝ) - b) = (b : ℝ) - c by ring,
    show (q : ℝ) - d - ((q : ℝ) - a) = (a : ℝ) - d by ring,
    show (q : ℝ) - d - ((q : ℝ) - b) = (b : ℝ) - d by ring,
    show (q : ℝ) - c - ((q : ℝ) - a) = (a : ℝ) - c by ring]
  rw [mul_comm (gammaGap δ ((b : ℝ) - d + δ * s))]

/-- Simultaneous rectangular complementation preserves a Jack branching
edge. The two off-diagonal Gamma gaps are exchanged by reversal. -/
theorem branchingProduct_complement {n q : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {μ : Fin n → ℕ} {lam : Fin (n + 1) → ℕ} (hμ : Antitone μ) (hint : Interlaces μ lam)
    (hlam : ∀ i, lam i ≤ q) :
    branchingProduct δ (complementRow q μ) (complementRow q lam) = branchingProduct δ μ lam := by
  let F (i j : Fin n) := if i ≤ j then
    branchFactor δ (lam i.castSucc) (μ i) (μ j) (lam j.succ) (j.val - i.val) else 1
  have hreindex : (∏ i : Fin n, ∏ j : Fin n, F i j) = ∏ i : Fin n, ∏ j : Fin n, F j.rev i.rev := by
    rw [Finset.prod_comm]
    calc
      _ = ∏ i : Fin n, ∏ j : Fin n, F j.rev i := by
        apply Finset.prod_congr rfl
        intro i _
        exact (Equiv.prod_comp Fin.revPerm (fun j => F j i)).symm
      _ = _ := (Equiv.prod_comp Fin.revPerm (fun i => ∏ j : Fin n, F j.rev i)).symm
  change _ = ∏ i : Fin n, ∏ j : Fin n, F i j
  rw [hreindex]
  unfold branchingProduct
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp only [F, Fin.rev_le_rev, complementRow, Fin.rev_succ, Fin.rev_castSucc]
  split_ifs with hij
  · have hdiff : j.val - i.val = i.rev.val - j.rev.val := by
      simp only [Fin.val_rev]
      omega
    rw [hdiff]
    exact branchFactor_complement hδ (hlam j.rev.castSucc) (hint j.rev).2
      (hμ (Fin.rev_le_rev.mpr hij)) (hint i.rev).1
  · rfl

/-- Complement every row of a Gelfand–Tsetlin pattern in the same rectangle. -/
def GTPattern.complement {n : ℕ} (a : GTPattern n) (q : ℕ) : GTPattern n where
  row r hr := complementRow q (a.row r hr)
  interlaces _ hr := complementRow_interlaces (a.interlaces _ hr)

private theorem GTPattern.row_le_of_top_le {n q : ℕ} (a : GTPattern n)
    (ht : ∀ i, a.row n le_rfl i ≤ q) {r : ℕ} (hr : r ≤ n) (i : Fin r) :
    a.row r hr i ≤ q := by
  have he := a.entry_le_above r i.val (n - r) (by omega) i.isLt
  have hEq : a.entry (r + (n - r)) i.val (by omega) (by omega) =
      a.entry n i.val le_rfl (by omega) := by
    apply GTPattern.entry_congr <;> omega
  rw [hEq] at he
  exact he.trans (ht ⟨i.val, by omega⟩)

private theorem GTPattern.complement_complement {n q : ℕ} (a : GTPattern n)
    (ht : ∀ i, a.row n le_rfl i ≤ q) : (a.complement q).complement q = a := by
  apply GTPattern.ext
  intro r hr i
  change complementRow q (complementRow q (a.row r hr)) i = a.row r hr i
  rw [complementRow_complement (a.row_le_of_top_le ht hr)]

private theorem GTPattern.weight_complement {n q : ℕ} (a : GTPattern n)
    (ht : ∀ i, a.row n le_rfl i ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    (a.complement q).weight δ = a.weight δ := by
  unfold GTPattern.weight
  apply Finset.prod_congr rfl
  intro r _
  exact branchingProduct_complement hδ (a.antitone_row r.val (by omega)) (a.interlaces r.val r.isLt)
    (a.row_le_of_top_le ht (by omega))

private theorem rowSum_complement_int {n q : ℕ} {row : Fin n → ℕ} (hq : ∀ i, row i ≤ q) :
    (rowSum (complementRow q row) : ℤ) = (n : ℤ) * (q : ℤ) - (rowSum row : ℤ) := by
  unfold rowSum
  push_cast [complementRow, Nat.cast_sub (hq _)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  exact Equiv.sum_comp Fin.revPerm (fun i => (row i : ℤ))

private theorem GTPattern.rowIncrement_complement_add {n q : ℕ} (a : GTPattern n)
    (ht : ∀ i, a.row n le_rfl i ≤ q) (i : Fin n) :
    (a.complement q).rowIncrement i + a.rowIncrement i = q := by
  suffices h : ((a.complement q).rowIncrement i : ℤ) + (a.rowIncrement i : ℤ) = q by
    exact_mod_cast h
  rw [rowIncrement_int, rowIncrement_int]
  change (rowSum (complementRow q (a.row (i.val + 1) i.isLt)) : ℤ) -
      (rowSum (complementRow q (a.row i.val (by omega))) : ℤ) +
      ((rowSum (a.row (i.val + 1) i.isLt) : ℤ) - (rowSum (a.row i.val (by omega)) : ℤ)) = _
  rw [rowSum_complement_int (a.row_le_of_top_le ht (by omega)),
    rowSum_complement_int (a.row_le_of_top_le ht (by omega))]
  push_cast
  ring

private theorem FixedTopPattern.toGTPattern_injective {n : ℕ} {top : Signature n} :
    Function.Injective (FixedTopPattern.toGTPattern (top := top)) := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

/-- The bijection of fixed-top patterns for complementary signatures. -/
def FixedTopPattern.complementEquiv {n q : ℕ} (top : Signature n) (hq : ∀ i, top.val i ≤ q) :
    FixedTopPattern top ≃ FixedTopPattern (top.complement q) where
  toFun a := ⟨a.toGTPattern.complement q, by
    change complementRow q (a.row n le_rfl) = complementRow q top.val
    rw [a.top_eq]⟩
  invFun b := ⟨b.toGTPattern.complement q, by
    change complementRow q (b.row n le_rfl) = top.val
    rw [b.top_eq]
    exact complementRow_complement hq⟩
  left_inv a := by
    apply FixedTopPattern.toGTPattern_injective
    exact a.toGTPattern.complement_complement (by simpa only [a.top_eq] using hq)
  right_inv b := by
    apply FixedTopPattern.toGTPattern_injective
    exact b.toGTPattern.complement_complement (fun i => by
      rw [b.top_eq]
      exact Nat.sub_le _ _)

private theorem jackMonomial_complement {n q : ℕ} (a : GTPattern n)
    (ht : ∀ i, a.row n le_rfl i ≤ q) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    (∏ i, z i ^ q) * jackMonomial a δ (fun i => (z i)⁻¹) =
      jackMonomial (a.complement q) δ z := by
  unfold jackMonomial
  rw [a.weight_complement ht hδ, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have he := a.rowIncrement_complement_add ht i
  calc
    z i ^ q * (z i)⁻¹ ^ a.rowIncrement i =
        z i ^ ((a.complement q).rowIncrement i + a.rowIncrement i) *
          (z i)⁻¹ ^ a.rowIncrement i := by rw [he]
    _ = _ := by
      rw [pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hz i)), mul_one]

/-- The monic Jack inversion identity underlying Forrester v1 (4.10).
The width may be any bound for the top row, including zero. -/
theorem jackEvaluation_rectangular_complement {n q : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (top : Signature n) (hq : ∀ i, top.val i ≤ q) (z : Fin n → ℂ)
    (hz : ∀ i, z i ≠ 0) :
    (∏ i, z i ^ q) * jackEvaluation δ hδ top (fun i => (z i)⁻¹) =
      jackEvaluation δ hδ (top.complement q) z := by
  unfold jackEvaluation
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (FixedTopPattern.complementEquiv top hq)
  intro a
  apply jackMonomial_complement a.toGTPattern (by simpa only [a.top_eq] using hq) hδ z hz

theorem jackEvaluation_one_rectangular_complement {n q : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (top : Signature n) (hq : ∀ i, top.val i ≤ q) :
    jackEvaluation δ hδ top (fun _ => 1) = jackEvaluation δ hδ (top.complement q) (fun _ => 1) := by
  simpa only [inv_one, one_pow, Finset.prod_const_one, one_mul] using
    jackEvaluation_rectangular_complement hδ top hq (fun _ => 1) (fun _ => one_ne_zero)

end
end CBetaE
