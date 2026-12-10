module

public import CircJacMoments.Targets
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The principal-specialization hook product in the pair-Gamma form of
Warnaar, arXiv:0708.3107, Theorem 3. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace CircJacMoments

noncomputable section

private theorem rowLen_eq_zero_of_colLen_le (κ : YoungDiagram) {k : ℕ}
    (hk : κ.colLen 0 ≤ k) : κ.rowLen k = 0 := by
  by_contra! h
  have hb : (k, 0) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  exact (Nat.not_lt_of_ge hk) (YoungDiagram.mem_iff_lt_colLen.mp hb)

private theorem filter_row_colLen (κ : YoungDiagram) {i k : ℕ} (hik : i < k) :
    (range (κ.rowLen i)).filter (fun j => κ.colLen j = k) =
      Ico (κ.rowLen k) (κ.rowLen (k - 1)) := by
  ext j
  simp only [mem_filter, mem_range, mem_Ico]
  have hleft : κ.rowLen k ≤ j ↔ κ.colLen j ≤ k := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen, not_lt]
  have hright : j < κ.rowLen (k - 1) ↔ k - 1 < κ.colLen j := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  rw [hleft, hright]
  constructor
  · rintro ⟨_, h⟩
    omega
  · rintro ⟨h₁, h₂⟩
    have hcol : κ.colLen j = k := by omega
    have hb : (k - 1, j) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr h₂
    exact ⟨(YoungDiagram.mem_iff_lt_rowLen.mp hb).trans_le
      (κ.rowLen_anti _ _ (by omega)), hcol⟩

private theorem prod_Ico_reflected_arm (a b w : ℕ) (hwb : b ≤ w) (z : ℝ) :
    (∏ j ∈ Ico a b, (((w - (j + 1) : ℕ) : ℝ) + z)) =
      rising (((w - b : ℕ) : ℝ) + z) (b - a) := by
  unfold rising
  refine prod_bij (M := ℝ) (fun j _ => b - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Ico] at hj
    rw [mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [mem_Ico] at hj₁ hj₂
    omega
  · intro l hl
    rw [mem_range] at hl
    refine ⟨b - 1 - l, mem_Ico.mpr ?_, by omega⟩
    omega
  · intro j hj
    simp only [mem_Ico] at hj
    rw [show w - (j + 1) = (w - b) + (b - 1 - j) by omega, Nat.cast_add]
    ring

/-- In a fixed row, columns of the same leg length form a contiguous block.
The shifted hook product on each block is a rising factorial. -/
theorem jackHook_row_add_eq_rising_product (κ : YoungDiagram) {N i : ℕ}
    (hκ : κ.colLen 0 ≤ N) (θ c : ℝ) :
    (∏ j ∈ range (κ.rowLen i),
      ((arm κ (i, j) : ℝ) + θ * ((leg κ (i, j) : ℝ) + 1) + c)) =
      ∏ k ∈ Ico (i + 1) (N + 1),
        rising (((κ.rowLen i - κ.rowLen (k - 1) : ℕ) : ℝ) + (((k - i : ℕ) : ℝ) * θ + c))
          (κ.rowLen (k - 1) - κ.rowLen k) := by
  have hmap (j : ℕ) (hj : j ∈ range (κ.rowLen i)) : κ.colLen j ∈ Ico (i + 1) (N + 1) := by
    have hb : (i, j) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr (mem_range.mp hj)
    exact mem_Ico.mpr ⟨YoungDiagram.mem_iff_lt_colLen.mp hb,
      Nat.lt_succ_of_le ((κ.colLen_anti 0 j (Nat.zero_le j)).trans hκ)⟩
  rw [← prod_fiberwise_of_maps_to hmap]
  refine prod_congr rfl fun k hk => ?_
  have hik : i < k := (mem_Ico.mp hk).1
  have hki : i ≤ k - 1 := by omega
  rw [filter_row_colLen κ hik]
  refine (prod_congr rfl fun j hj => ?_).trans
    (prod_Ico_reflected_arm (κ.rowLen k) (κ.rowLen (k - 1)) (κ.rowLen i)
      (κ.rowLen_anti i (k - 1) hki) (((k - i : ℕ) : ℝ) * θ + c))
  have hcol : κ.colLen j = k := by
    have hf := mem_filter.mp ((filter_row_colLen κ hik).symm ▸ hj)
    exact hf.2
  unfold arm leg
  simp only
  rw [hcol,
    show ((k - (i + 1) : ℕ) : ℝ) + 1 = ((k - i : ℕ) : ℝ) by
      exact_mod_cast (show k - (i + 1) + 1 = k - i by omega)]
  ring

/-- Row grouping for the unshifted hook. -/
theorem jackHook_row_eq_rising_product (κ : YoungDiagram) {N i : ℕ}
    (hκ : κ.colLen 0 ≤ N) (θ : ℝ) :
    (∏ j ∈ range (κ.rowLen i),
      ((arm κ (i, j) : ℝ) + θ * ((leg κ (i, j) : ℝ) + 1))) =
      ∏ k ∈ Ico (i + 1) (N + 1),
        rising (((κ.rowLen i - κ.rowLen (k - 1) : ℕ) : ℝ) + ((k - i : ℕ) : ℝ) * θ)
          (κ.rowLen (k - 1) - κ.rowLen k) := by
  simpa only [add_zero] using jackHook_row_add_eq_rising_product (i := i) κ hκ θ 0

private theorem rising_eq_realGamma_div {x : ℝ} (hx : 0 < x) (k : ℕ) :
    rising x k = Real.Gamma (x + k) / Real.Gamma x := by
  induction k with
  | zero => simp [rising, (Real.Gamma_pos_of_pos hx).ne']
  | succ k ih =>
    rw [rising, prod_range_succ, ← rising, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity)]
    ring

private theorem prod_Ico_cross_div (A B : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hA : ∀ k ∈ Ico m n, A k ≠ 0) (hB : ∀ k ∈ Ico m n, B (k + 1) ≠ 0)
    (hBm : B m ≠ 0) :
    (∏ k ∈ Ico m (n + 1), A k / B k) * (∏ k ∈ Ico m n, B (k + 1) / A k) =
      A n / B m := by
  rw [prod_div_distrib, prod_div_distrib, prod_Ico_succ_top hmn A]
  have hsplit : (∏ k ∈ Ico m (n + 1), B k) = B m * ∏ k ∈ Ico m n, B (k + 1) := by
    rw [prod_eq_prod_Ico_succ_bot (Nat.lt_succ_of_le hmn) B, prod_Ico_add' B m n 1]
  rw [hsplit]
  field_simp [prod_ne_zero_iff.mpr hA, prod_ne_zero_iff.mpr hB, hBm]

private def jackShapePair (κ : YoungDiagram) (θ : ℝ) (i k : ℕ) : ℝ :=
  Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + ((k : ℝ) - i + 1) * θ) /
    Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + ((k : ℝ) - i) * θ)

private def jackEmptyPair (θ : ℝ) (i k : ℕ) : ℝ :=
  Real.Gamma (((k : ℝ) - i + 1) * θ) / Real.Gamma (((k : ℝ) - i) * θ)

/-- Telescoping the shifted rising products leaves one leading Gamma
term and the pair ratios involving later rows. -/
theorem jackHook_row_add_mul_shapePair (κ : YoungDiagram) {N i : ℕ}
    (hκ : κ.colLen 0 ≤ N) (hi : i < N) {θ : ℝ} (hθ : 0 < θ) (c : ℝ)
    (hc : 0 < θ + c) :
    (∏ j ∈ range (κ.rowLen i),
      ((arm κ (i, j) : ℝ) + θ * ((leg κ (i, j) : ℝ) + 1) + c)) *
      (∏ k ∈ Ico (i + 1) N,
        (Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + (((k : ℝ) - i + 1) * θ + c)) /
          Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + (((k : ℝ) - i) * θ + c)))) =
      Real.Gamma ((κ.rowLen i : ℝ) + (((N : ℝ) - i) * θ + c)) / Real.Gamma (θ + c) := by
  let A (k : ℕ) : ℝ := (κ.rowLen i : ℝ) - κ.rowLen k + (((k : ℝ) - i) * θ + c)
  let B (k : ℕ) : ℝ := (κ.rowLen i : ℝ) - κ.rowLen (k - 1) + (((k : ℝ) - i) * θ + c)
  have hshift {k : ℕ} (hik : i < k) : 0 < ((k : ℝ) - i) * θ + c := by
    have hik' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    have hm := mul_le_mul_of_nonneg_right (by linarith only [hik'] : 1 ≤ (k : ℝ) - i) hθ.le
    linarith only [hm, hc]
  have ha {k : ℕ} (hik : i < k) : 0 < A k := by
    apply add_pos_of_nonneg_of_pos _ (hshift hik)
    exact sub_nonneg.mpr (by exact_mod_cast κ.rowLen_anti i k hik.le)
  have hb {k : ℕ} (hik : i < k) : 0 < B k := by
    apply add_pos_of_nonneg_of_pos _ (hshift hik)
    have hk : i ≤ k - 1 := by omega
    exact sub_nonneg.mpr (by exact_mod_cast κ.rowLen_anti i (k - 1) hk)
  have hΓ {x : ℝ} (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hB₁ : B (i + 1) = θ + c := by
    unfold B
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hAN : A N = (κ.rowLen i : ℝ) + (((N : ℝ) - i) * θ + c) := by
    simp [A, rowLen_eq_zero_of_colLen_le κ hκ]
  rw [jackHook_row_add_eq_rising_product κ hκ θ c]
  calc
    _ = (∏ k ∈ Ico (i + 1) (N + 1), Real.Gamma (A k) / Real.Gamma (B k)) *
          (∏ k ∈ Ico (i + 1) N, Real.Gamma (B (k + 1)) / Real.Gamma (A k)) := by
      congr 1
      · refine prod_congr rfl fun k hk => ?_
        have hik : i < k := (mem_Ico.mp hk).1
        have hki : i ≤ k - 1 := by omega
        have hrows := κ.rowLen_anti i (k - 1) hki
        have hnext := κ.rowLen_anti (k - 1) k (Nat.sub_le _ _)
        rw [Nat.cast_sub hrows, Nat.cast_sub hik.le]
        change rising (B k) (κ.rowLen (k - 1) - κ.rowLen k) = _
        rw [rising_eq_realGamma_div (hb hik), Nat.cast_sub hnext]
        rw [show B k + ((κ.rowLen (k - 1) : ℝ) - κ.rowLen k) = A k by
          dsimp [A, B]
          ring]
      · refine prod_congr rfl fun k _ => ?_
        unfold A B
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        congr 2
        ring
    _ = Real.Gamma (A N) / Real.Gamma (B (i + 1)) :=
      prod_Ico_cross_div (fun k => Real.Gamma (A k)) (fun k => Real.Gamma (B k)) hi
        (fun k hk => hΓ (ha (mem_Ico.mp hk).1))
        (fun k hk => hΓ (hb ((show i < k from (mem_Ico.mp hk).1).trans (Nat.lt_succ_self k))))
        (hΓ (hb (Nat.lt_succ_self i)))
    _ = _ := by rw [hAN, hB₁]

/-- The row Gamma telescope for the unshifted hook. -/
theorem jackHook_row_mul_shapePair (κ : YoungDiagram) {N i : ℕ}
    (hκ : κ.colLen 0 ≤ N) (hi : i < N) {θ : ℝ} (hθ : 0 < θ) :
    (∏ j ∈ range (κ.rowLen i),
      ((arm κ (i, j) : ℝ) + θ * ((leg κ (i, j) : ℝ) + 1))) *
      (∏ k ∈ Ico (i + 1) N,
        (Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + ((k : ℝ) - i + 1) * θ) /
          Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + ((k : ℝ) - i) * θ))) =
      Real.Gamma ((κ.rowLen i : ℝ) + ((N : ℝ) - i) * θ) / Real.Gamma θ := by
  simpa only [add_zero] using jackHook_row_add_mul_shapePair κ hκ hi hθ 0 (by simpa)

private theorem jackEmptyPair_prod {N i : ℕ} (hi : i < N) {θ : ℝ} (hθ : 0 < θ) :
    (∏ k ∈ Ico (i + 1) N, jackEmptyPair θ i k) =
      Real.Gamma (((N : ℝ) - i) * θ) / Real.Gamma θ := by
  have hcol : (⊥ : YoungDiagram).colLen 0 ≤ 0 := by
    by_contra! h
    have hb : (0, 0) ∈ (⊥ : YoungDiagram) := YoungDiagram.mem_iff_lt_colLen.mpr h
    simp at hb
  have hrow (k : ℕ) : (⊥ : YoungDiagram).rowLen k = 0 :=
    rowLen_eq_zero_of_colLen_le _ (hcol.trans (Nat.zero_le k))
  simpa [hrow, jackEmptyPair] using
    (jackHook_row_mul_shapePair (⊥ : YoungDiagram) (hcol.trans (Nat.zero_le N)) hi hθ)

private theorem jackHook_scaledRow_eq_pairProduct (κ : YoungDiagram) {N i : ℕ}
    (hκ : κ.colLen 0 ≤ N) (hi : i < N) {θ : ℝ} (hθ : 0 < θ) :
    (∏ j ∈ range (κ.rowLen i),
      ((((N : ℝ) - i) * θ + j) /
        ((arm κ (i, j) : ℝ) + θ * ((leg κ (i, j) : ℝ) + 1)))) =
      ∏ k ∈ Ico (i + 1) N, jackShapePair κ θ i k / jackEmptyPair θ i k := by
  have hb : 0 < ((N : ℝ) - i) * θ :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hi)) hθ
  have hden : 0 < ∏ j ∈ range (κ.rowLen i),
      ((arm κ (i, j) : ℝ) + θ * ((leg κ (i, j) : ℝ) + 1)) :=
    prod_pos fun _ _ => by positivity
  have hempty := jackEmptyPair_prod hi hθ
  have hempty' : (∏ k ∈ Ico (i + 1) N, jackEmptyPair θ i k) ≠ 0 := by
    rw [hempty]
    exact (div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hθ)).ne'
  rw [prod_div_distrib, prod_div_distrib]
  change rising (((N : ℝ) - i) * θ) (κ.rowLen i) / _ = _
  apply (div_eq_div_iff hden.ne' hempty').2
  rw [rising_eq_realGamma_div hb, hempty, mul_comm (∏ k ∈ Ico (i + 1) N, jackShapePair κ θ i k)]
  change _ = (∏ j ∈ range (κ.rowLen i),
      ((arm κ (i, j) : ℝ) + θ * ((leg κ (i, j) : ℝ) + 1))) *
      (∏ k ∈ Ico (i + 1) N,
        (Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + ((k : ℝ) - i + 1) * θ) /
          Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + ((k : ℝ) - i) * θ)))
  rw [jackHook_row_mul_shapePair κ hκ hi hθ, add_comm (((N : ℝ) - i) * θ) (κ.rowLen i : ℝ)]
  field_simp [(Real.Gamma_pos_of_pos hb).ne', (Real.Gamma_pos_of_pos hθ).ne']

/-- The box product for Jack principal specialization equals the quotient of
the shape pair product and its empty-diagram value in Warnaar's Theorem 3.
Here `θ` is the Vandermonde exponent divided by two. -/
theorem jackPrincipalHookProduct_eq_pairGamma (κ : YoungDiagram) {N : ℕ}
    (hκ : κ.colLen 0 ≤ N) {θ : ℝ} (hθ : 0 < θ) :
    (∏ b ∈ κ.cells, (((N : ℝ) + (1 / θ) * (b.2 : ℝ) - b.1) /
      ((1 / θ) * (arm κ b : ℝ) + leg κ b + 1))) =
      ∏ i ∈ range N, ∏ k ∈ Ico (i + 1) N,
        ((Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + ((k : ℝ) - i + 1) * θ) /
          Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + ((k : ℝ) - i) * θ)) /
          (Real.Gamma (((k : ℝ) - i + 1) * θ) / Real.Gamma (((k : ℝ) - i) * θ))) := by
  have hmap (b : ℕ × ℕ) (hb : b ∈ κ.cells) : b.1 ∈ range N := by
    have h₀ : (b.1, 0) ∈ κ := κ.up_left_mem le_rfl (Nat.zero_le b.2) hb
    exact mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp h₀).trans_le hκ)
  rw [← prod_fiberwise_of_maps_to hmap]
  refine prod_congr rfl fun i hi => ?_
  change (∏ b ∈ κ.row i, (((N : ℝ) + (1 / θ) * (b.2 : ℝ) - b.1) /
      ((1 / θ) * (arm κ b : ℝ) + leg κ b + 1))) =
    ∏ k ∈ Ico (i + 1) N, jackShapePair κ θ i k / jackEmptyPair θ i k
  rw [YoungDiagram.row_eq_prod, prod_product, prod_singleton]
  refine (prod_congr rfl fun j _ => ?_).trans
    (jackHook_scaledRow_eq_pairProduct κ hκ (mem_range.mp hi) hθ)
  have hnum : θ * ((N : ℝ) + (1 / θ) * (j : ℝ) - i) = ((N : ℝ) - i) * θ + j := by
    field_simp [hθ.ne']
    ring
  have hden : θ * ((1 / θ) * (arm κ (i, j) : ℝ) + leg κ (i, j) + 1) =
      (arm κ (i, j) : ℝ) + θ * ((leg κ (i, j) : ℝ) + 1) := by
    field_simp [hθ.ne']
    ring
  rw [← hnum, ← hden, mul_div_mul_left _ _ hθ.ne']

end
end CircJacMoments
