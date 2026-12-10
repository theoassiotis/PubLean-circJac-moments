module

public import CircJacMoments.Targets
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The Gamma factors in the rectangular-complement step of Forrester,
arXiv:2012.08618v1, (4.11)–(4.12). The resulting factors are those in (38)
of arXiv:2110.05406v2, including the upper Jacobi exponent `μ`. -/

@[expose] public section

open scoped BigOperators

namespace CircJacMoments

noncomputable section

/-- The labelled Selberg Gamma product for exponents `ν, μ` and
Vandermonde exponent `2 * θ`. -/
def selbergGammaProduct (N : ℕ) (θ ν μ : ℝ) : ℝ :=
  ∏ j : Fin N,
    (Real.Gamma (ν + 1 + (j.val : ℝ) * θ) *
      (Real.Gamma (μ + 1 + (j.val : ℝ) * θ) *
        Real.Gamma (1 + ((j.val : ℝ) + 1) * θ))) /
      (Real.Gamma (ν + μ + 2 + (((N - 1 : ℕ) : ℝ) + j.val) * θ) *
        Real.Gamma (1 + θ))

theorem selbergGammaProduct_pos (N : ℕ) {θ ν μ : ℝ}
    (hθ : 0 < θ) (hν : -1 < ν) (hμ : -1 < μ) :
    0 < selbergGammaProduct N θ ν μ := by
  unfold selbergGammaProduct
  refine Finset.prod_pos fun j _ => div_pos ?_ ?_
  · exact mul_pos
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (by linarith only [hν]) (by positivity)))
      (mul_pos
        (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (by linarith only [hμ]) (by positivity)))
        (Real.Gamma_pos_of_pos (by positivity)))
  · exact mul_pos
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (by linarith only [hν, hμ]) (by positivity)))
      (Real.Gamma_pos_of_pos (by positivity))

/-- The generalized rising factorial expressed as a product over padded rows. -/
def finiteRowsGeneralizedRising {N : ℕ} (α x : ℝ) (rows : Fin N → ℕ) : ℝ :=
  ∏ i : Fin N, rising (x - (i.val : ℝ) / α) (rows i)

/-- Row lengths of the complement after a half-turn of the rectangle. -/
def rectangleComplementRows {N : ℕ} (q : ℕ) (rows : Fin N → ℕ) : Fin N → ℕ :=
  fun i => q - rows (Fin.revPerm i)

/-- Grouping boxes by row and padding with zero rows leaves the generalized
rising factorial unchanged. -/
theorem generalizedRising_eq_finiteRows (κ : YoungDiagram) {N : ℕ}
    (hκ : κ.colLen 0 ≤ N) (α x : ℝ) :
    generalizedRising α x κ =
      finiteRowsGeneralizedRising α x (fun i : Fin N => κ.rowLen i.val) := by
  have hrow (b : ℕ × ℕ) (hb : b ∈ κ.cells) : b.1 ∈ Finset.range N := by
    rw [Finset.mem_range]
    have hb₀ : (b.1, 0) ∈ κ := κ.up_left_mem le_rfl (Nat.zero_le b.2) hb
    exact (YoungDiagram.mem_iff_lt_colLen.mp hb₀).trans_le hκ
  unfold generalizedRising finiteRowsGeneralizedRising
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => rising (x - (i : ℝ) / α) (κ.rowLen i)) N,
    ← Finset.prod_fiberwise_of_maps_to hrow]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (∏ b ∈ κ.row i, (x - (b.1 : ℝ) / α + b.2)) = rising (x - (i : ℝ) / α) (κ.rowLen i)
  rw [YoungDiagram.row_eq_prod, Finset.prod_product, Finset.prod_singleton, rising]

/-- Remove padded zero rows when their product factors equal one. -/
theorem youngDiagram_prod_fin_rows_eq_prod_range
    {M : Type*} [CommMonoid M] (κ : YoungDiagram) {N : ℕ} (hκ : κ.colLen 0 ≤ N)
    (f : ℕ → ℕ → M) (hf : ∀ i < N, κ.colLen 0 ≤ i → f i 0 = 1) :
    (∏ i : Fin N, f i.val (κ.rowLen i.val)) =
      ∏ i ∈ Finset.range (κ.colLen 0), f i (κ.rowLen i) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => f i (κ.rowLen i)) N]
  symm
  refine Finset.prod_subset (Finset.range_mono hκ) fun i hi hnot => ?_
  have hN := Finset.mem_range.mp hi
  have hc : κ.colLen 0 ≤ i := Nat.le_of_not_gt fun h => hnot (Finset.mem_range.mpr h)
  have hz : κ.rowLen i = 0 := by
    by_contra! h
    have hb : (i, 0) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
    exact (Nat.not_lt_of_ge hc) (YoungDiagram.mem_iff_lt_colLen.mp hb)
  rw [hz, hf i hN hc]

/-- A diagram's complement in an `N` by `q` rectangle, after rotating
the remaining boxes by a half-turn. Its rows are padded to length `N`. -/
def rectangleComplementDiagram (N q : ℕ) (κ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn (rectangleComplementRows q (fun i : Fin N => κ.rowLen i.val)))
    (by
      rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn, rectangleComplementRows, Fin.revPerm_apply, ge_iff_le]
      apply Nat.sub_le_sub_left
      apply κ.rowLen_anti
      exact Fin.rev_le_rev.mpr hij.le)

theorem rectangleComplementDiagram_rowLen (N q : ℕ) (κ : YoungDiagram) (i : Fin N) :
    (rectangleComplementDiagram N q κ).rowLen i.val =
      rectangleComplementRows q (fun j : Fin N => κ.rowLen j.val) i := by
  have hi : i.val < (List.ofFn (rectangleComplementRows q (fun j : Fin N => κ.rowLen j.val))).length :=
    List.length_ofFn ▸ i.isLt
  rw [rectangleComplementDiagram]
  exact (YoungDiagram.rowLen_ofRowLens ⟨i.val, hi⟩).trans (by simp)

theorem rectangleComplementDiagram_colLen_zero_le (N q : ℕ) (κ : YoungDiagram) :
    (rectangleComplementDiagram N q κ).colLen 0 ≤ N := by
  by_contra! h
  have hc := YoungDiagram.mem_iff_lt_colLen.mpr h
  rw [rectangleComplementDiagram, YoungDiagram.mem_ofRowLens] at hc
  obtain ⟨hN, _⟩ := hc
  simp at hN

private theorem rising_eq_realGamma_div {x : ℝ} (hx : 0 < x) (k : ℕ) :
    rising x k = Real.Gamma (x + k) / Real.Gamma x := by
  induction k with
  | zero => simp [rising, (Real.Gamma_pos_of_pos hx).ne']
  | succ k ih =>
    rw [rising, Finset.prod_range_succ, ← rising, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity)]
    ring

private theorem gamma_complement_row {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) (hd : d ≠ 0)
    (q k : ℕ) (hk : k ≤ q) :
    ((Real.Gamma a * c / (Real.Gamma b * d)) /
      (Real.Gamma (a + q) * c / (Real.Gamma (b + q) * d))) *
        (rising a (q - k) / rising b (q - k)) =
      (Real.Gamma (a + q - k) / Real.Gamma (a + q)) *
        (Real.Gamma (b + q) / Real.Gamma (b + q - k)) := by
  have harg (x : ℝ) : x + (q : ℝ) - (k : ℝ) = x + ((q - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, add_sub_assoc]
  rw [rising_eq_realGamma_div ha, rising_eq_realGamma_div hb, harg a, harg b]
  have hΓ (x : ℝ) (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  field_simp [hΓ _ ha, hΓ _ hb, hΓ (a + q) (by positivity), hΓ (b + q) (by positivity),
    hΓ (b + ((q - k : ℕ) : ℝ)) (by positivity), hc, hd]

/-- Gamma-product cancellation in the Selberg evaluation of a rectangular
complement, with zero-based row and Gamma-product indices. -/
theorem selbergGammaProduct_complement_ratio {N q : ℕ} {θ ν μ : ℝ}
    {rows : Fin N → ℕ} (hθ : 0 < θ) (hν : -1 < ν - (q : ℝ)) (hμ : -1 < μ)
    (hrows : ∀ i, rows i ≤ q) :
    (selbergGammaProduct N θ (ν - q) μ / selbergGammaProduct N θ ν μ) *
      (finiteRowsGeneralizedRising (1 / θ)
          (ν - q + ((N - 1 : ℕ) : ℝ) * θ + 1) (rectangleComplementRows q rows) /
        finiteRowsGeneralizedRising (1 / θ)
          (ν - q + μ + 2 * ((N - 1 : ℕ) : ℝ) * θ + 2) (rectangleComplementRows q rows)) =
      ∏ j : Fin N,
        (Real.Gamma (ν + 1 + (j.val : ℝ) * θ - rows j) /
          Real.Gamma (ν + 1 + (j.val : ℝ) * θ)) *
        (Real.Gamma (ν + μ + 2 + (((N - 1 : ℕ) : ℝ) + j.val) * θ) /
          Real.Gamma (ν + μ + 2 + (((N - 1 : ℕ) : ℝ) + j.val) * θ - rows j)) := by
  have hrev (a : ℝ) : selbergGammaProduct N θ a μ =
      ∏ i : Fin N,
        (Real.Gamma (a + 1 + (i.rev.val : ℝ) * θ) *
          (Real.Gamma (μ + 1 + (i.rev.val : ℝ) * θ) *
            Real.Gamma (1 + ((i.rev.val : ℝ) + 1) * θ))) /
          (Real.Gamma (a + μ + 2 + (((N - 1 : ℕ) : ℝ) + i.rev.val) * θ) *
            Real.Gamma (1 + θ)) :=
    (Equiv.prod_comp (Fin.revPerm (n := N)) _).symm
  rw [hrev (ν - q), hrev ν]
  simp only [finiteRowsGeneralizedRising, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  simp only [rectangleComplementRows, Fin.revPerm_apply]
  have hi : i.val < N := i.isLt
  have hindex : i.rev.val + i.val = N - 1 := by rw [Fin.val_rev]; omega
  have hindex' : (i.rev.val : ℝ) + (i.val : ℝ) = ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast hindex
  let a : ℝ := ν - q + 1 + (i.rev.val : ℝ) * θ
  let b : ℝ := ν - q + μ + 2 + (((N - 1 : ℕ) : ℝ) + i.rev.val) * θ
  have ha : 0 < a := add_pos_of_pos_of_nonneg (by linarith only [hν]) (by positivity)
  have hb : 0 < b := add_pos_of_pos_of_nonneg (by linarith only [hν, hμ]) (by positivity)
  have hμ' : 0 < μ + 1 + (i.rev.val : ℝ) * θ :=
    add_pos_of_pos_of_nonneg (by linarith only [hμ]) (by positivity)
  have haR : ν - (q : ℝ) + ((N - 1 : ℕ) : ℝ) * θ + 1 - (i.val : ℝ) / (1 / θ) = a := by
    rw [one_div, div_inv_eq_mul, ← hindex']
    dsimp [a]
    ring
  have hbR : ν - (q : ℝ) + μ + 2 * ((N - 1 : ℕ) : ℝ) * θ + 2 -
      (i.val : ℝ) / (1 / θ) = b := by
    rw [one_div, div_inv_eq_mul]
    change ν - (q : ℝ) + μ + 2 * ((N - 1 : ℕ) : ℝ) * θ + 2 - (i.val : ℝ) * θ =
      ν - (q : ℝ) + μ + 2 + (((N - 1 : ℕ) : ℝ) + i.rev.val) * θ
    rw [← hindex']
    ring
  have haQ : ν + 1 + (i.rev.val : ℝ) * θ = a + (q : ℝ) := by dsimp [a]; ring
  have hbQ : ν + μ + 2 + (((N - 1 : ℕ) : ℝ) + i.rev.val) * θ = b + (q : ℝ) := by
    dsimp [b]
    ring
  rw [haR, hbR, haQ, hbQ]
  exact gamma_complement_row ha hb
    (mul_ne_zero (Real.Gamma_pos_of_pos hμ').ne' (Real.Gamma_pos_of_pos (by positivity)).ne')
    (Real.Gamma_pos_of_pos (by positivity)).ne' q (rows i.rev) (hrows i.rev)

/-- The Selberg ratio for a diagram in an `N` by `q` rectangle. Its
Gamma product ranges over the occupied rows, as in (38). -/
theorem selbergGammaProduct_youngDiagramComplement_ratio {N q : ℕ} {θ ν μ : ℝ}
    (κ : YoungDiagram) (hκN : κ.colLen 0 ≤ N) (hκq : κ.rowLen 0 ≤ q)
    (hθ : 0 < θ) (hν : -1 < ν - (q : ℝ)) (hμ : -1 < μ) :
    (selbergGammaProduct N θ (ν - q) μ / selbergGammaProduct N θ ν μ) *
      (generalizedRising (1 / θ) (ν - q + ((N - 1 : ℕ) : ℝ) * θ + 1)
          (rectangleComplementDiagram N q κ) /
        generalizedRising (1 / θ) (ν - q + μ + 2 * ((N - 1 : ℕ) : ℝ) * θ + 2)
          (rectangleComplementDiagram N q κ)) =
      ∏ j ∈ Finset.range (κ.colLen 0),
        (Real.Gamma (ν + 1 + (j : ℝ) * θ - κ.rowLen j) /
          Real.Gamma (ν + 1 + (j : ℝ) * θ)) *
        (Real.Gamma (ν + μ + 2 + (((N - 1 : ℕ) : ℝ) + j) * θ) /
          Real.Gamma (ν + μ + 2 + (((N - 1 : ℕ) : ℝ) + j) * θ - κ.rowLen j)) := by
  have hbar := rectangleComplementDiagram_colLen_zero_le N q κ
  have hrow (j : Fin N) : κ.rowLen j.val ≤ q :=
    (κ.rowLen_anti 0 j.val (Nat.zero_le j.val)).trans hκq
  rw [generalizedRising_eq_finiteRows _ hbar, generalizedRising_eq_finiteRows _ hbar]
  simp_rw [rectangleComplementDiagram_rowLen]
  refine (selbergGammaProduct_complement_ratio hθ hν hμ hrow).trans ?_
  refine youngDiagram_prod_fin_rows_eq_prod_range κ hκN (fun j k =>
    (Real.Gamma (ν + 1 + (j : ℝ) * θ - k) / Real.Gamma (ν + 1 + (j : ℝ) * θ)) *
      (Real.Gamma (ν + μ + 2 + (((N - 1 : ℕ) : ℝ) + j) * θ) /
        Real.Gamma (ν + μ + 2 + (((N - 1 : ℕ) : ℝ) + j) * θ - k))) ?_
  intro j _ _
  have hν' : -1 < ν := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hA : 0 < ν + 1 + (j : ℝ) * θ :=
    add_pos_of_pos_of_nonneg (by linarith only [hν']) (by positivity)
  have hB : 0 < ν + μ + 2 + (((N - 1 : ℕ) : ℝ) + j) * θ :=
    add_pos_of_pos_of_nonneg (by linarith only [hν', hμ]) (by positivity)
  simp [(Real.Gamma_pos_of_pos hA).ne', (Real.Gamma_pos_of_pos hB).ne']

end
end CircJacMoments
