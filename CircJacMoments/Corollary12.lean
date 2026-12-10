module

public import CircJacMoments.HuaPickrellNormalization

/-! The second-moment calculation preceding Corollary 1.2 and the
strictly positive normalization obtained from it. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace CircJacMoments

private def partitionTwoOnes : Nat.Partition 2 :=
  Nat.Partition.ofSums 2 ({1, 1} : Multiset ℕ) (by decide)

private theorem partitionTwoOnes_parts : partitionTwoOnes.parts = ({1, 1} : Multiset ℕ) := by
  decide

private theorem partitionTwo_cases (p : Nat.Partition 2) :
    p = Nat.Partition.indiscrete 2 ∨ p = partitionTwoOnes := by
  by_cases h : 2 ∈ p.parts
  · left
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h
    have hsum := p.parts_sum
    rw [hs, Multiset.sum_cons] at hsum
    have hzero : s.sum = 0 := by omega
    have hs0 : s = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro a ha
      have hp : a ∈ p.parts := by rw [hs]; exact Multiset.mem_cons_of_mem ha
      exact (p.parts_pos hp).ne' (Multiset.sum_eq_zero_iff.mp hzero a ha)
    apply Nat.Partition.ext
    rw [hs, hs0, Nat.Partition.indiscrete_parts (by decide)]
    rfl
  · right
    have hrepl : p.parts = Multiset.replicate p.parts.card 1 := by
      apply Multiset.eq_replicate_card.mpr
      intro a ha
      have hpos := p.parts_pos ha
      have hle := (Multiset.le_sum_of_mem ha).trans_eq p.parts_sum
      have hne : a ≠ 2 := fun he => h (he ▸ ha)
      omega
    have hcard : p.parts.card = 2 := by
      calc
        _ = (Multiset.replicate p.parts.card 1).sum := by simp
        _ = _ := by rw [← hrepl, p.parts_sum]
    apply Nat.Partition.ext
    rw [hrepl, hcard, partitionTwoOnes_parts]
    decide

private theorem partitionTwo_ne : Nat.Partition.indiscrete 2 ≠ partitionTwoOnes := by
  intro h
  have he := congrArg Nat.Partition.parts h
  rw [Nat.Partition.indiscrete_parts (by decide), partitionTwoOnes_parts] at he
  exact (by decide : ({2} : Multiset ℕ) ≠ {1, 1}) he

private theorem univ_partitionTwo :
    (Finset.univ : Finset (Nat.Partition 2)) = {Nat.Partition.indiscrete 2, partitionTwoOnes} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact partitionTwo_cases p

private theorem cells_eq_cellsOfRowLens (κ : YoungDiagram) :
    κ.cells = YoungDiagram.cellsOfRowLens κ.rowLens :=
  congrArg YoungDiagram.cells (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := κ)).symm

private theorem cells_partitionZero (p : Nat.Partition 0) :
    (YoungDiagram.ofPartition p).cells = ∅ :=
  Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition p)

private theorem cells_partitionOne (p : Nat.Partition 1) :
    (YoungDiagram.ofPartition p).cells = {(0, 0)} := by
  rw [cells_eq_cellsOfRowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Nat.Partition.partition_one_parts, Multiset.sort_singleton]
  decide

private theorem cells_partitionTwoHorizontal :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)).cells = {(0, 0), (0, 1)} := by
  rw [cells_eq_cellsOfRowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Nat.Partition.indiscrete_parts (by decide), Multiset.sort_singleton]
  decide

private theorem cells_partitionTwoVertical :
    (YoungDiagram.ofPartition partitionTwoOnes).cells = {(0, 0), (1, 0)} := by
  rw [cells_eq_cellsOfRowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    partitionTwoOnes_parts]
  have hsort : ({1, 1} : Multiset ℕ).sort (· ≥ ·) = [1, 1] := by
    change (↑([1, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by decide)
  rw [hsort]
  decide

private theorem partitionOne_hooks (p : Nat.Partition 1) (α : ℝ) :
    hookProduct α (YoungDiagram.ofPartition p) (0, 0) = α := by
  let κ := YoungDiagram.ofPartition p
  have hr : κ.rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, cells_partitionOne]
    decide
  have hc : κ.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, cells_partitionOne]
    decide
  change hookProduct α κ (0, 0) = _
  norm_num [hookProduct, arm, leg, hr, hc]

private theorem partitionTwoHorizontal_hooks (α : ℝ) :
    let κ := YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)
    hookProduct α κ (0, 0) = 2 * α * (α + 1) ∧ hookProduct α κ (0, 1) = α := by
  let κ := YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)
  have hr : κ.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, cells_partitionTwoHorizontal]
    decide
  have hc0 : κ.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, cells_partitionTwoHorizontal]
    decide
  have hc1 : κ.colLen 1 = 1 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, cells_partitionTwoHorizontal]
    decide
  change hookProduct α κ (0, 0) = _ ∧ hookProduct α κ (0, 1) = _
  constructor
  · have hA : arm κ (0, 0) = 1 := by simp [arm, hr]
    have hL : leg κ (0, 0) = 0 := by simp [leg, hc0]
    rw [hookProduct, hA, hL]
    push_cast
    ring
  · norm_num [hookProduct, arm, leg, hr, hc1]

private theorem partitionTwoVertical_hooks (α : ℝ) :
    let κ := YoungDiagram.ofPartition partitionTwoOnes
    hookProduct α κ (0, 0) = (α + 1) * 2 ∧ hookProduct α κ (1, 0) = α := by
  let κ := YoungDiagram.ofPartition partitionTwoOnes
  have hr0 : κ.rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, cells_partitionTwoVertical]
    decide
  have hr1 : κ.rowLen 1 = 1 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, cells_partitionTwoVertical]
    decide
  have hc : κ.colLen 0 = 2 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, cells_partitionTwoVertical]
    decide
  change hookProduct α κ (0, 0) = _ ∧ hookProduct α κ (1, 0) = _
  norm_num [hookProduct, arm, leg, hr0, hr1, hc]

/-- The second moment in (7), computed from its four partitions. -/
theorem evenMomentFormula_one {β τ : ℝ} (hβ : 0 < β) (hτ : 1 / 2 < τ) :
    evenMomentFormula β τ 1 = β / ((2 * τ - 1) * (4 * τ + β)) := by
  let F (k : ℕ) (p : Nat.Partition k) : ℝ :=
    let κ := YoungDiagram.ofPartition p
    rising (-2) k * (2 : ℝ) ^ k / generalizedRising (β / 2) (4 * τ / β) κ *
      ∏ b ∈ κ.cells, (β / 2 * (b.2 : ℝ) + τ - b.1) / hookProduct (β / 2) κ b
  have he0 (p : Nat.Partition 0) : F 0 p = 1 := by
    simp [F, generalizedRising, rising, cells_partitionZero]
  have he1 (p : Nat.Partition 1) : F 1 p = -2 := by
    simp [F, generalizedRising, rising, cells_partitionOne, partitionOne_hooks]
    have ht : 0 < τ := by linarith
    field_simp
    ring
  have hτ0 : 0 < τ := by linarith
  have hτ1 : 0 < 2 * τ - 1 := by linarith
  have hbτ : 0 < 4 * τ + β := by positivity
  have hb2 : 0 < β / 2 + 1 := by positivity
  have hA : 0 < 4 * τ / β + 1 := by positivity
  have hB : 0 < 4 * τ / β - 1 / (β / 2) := by
    rw [show 4 * τ / β - 1 / (β / 2) = (2 * (2 * τ - 1)) / β by field_simp; ring]
    positivity
  have hτB : 0 < -2 + τ * 4 := by linarith
  have heH : F 2 (Nat.Partition.indiscrete 2) =
      (8 / ((4 * τ / β) * (4 * τ / β + 1))) *
        ((τ / (β * (β / 2 + 1))) * ((β / 2 + τ) / (β / 2))) := by
    have hh := partitionTwoHorizontal_hooks (β / 2)
    dsimp only at hh
    simp [F, generalizedRising, rising, Finset.prod_range_succ, cells_partitionTwoHorizontal,
      Finset.prod_insert, hh.1, hh.2]
    field_simp
    ring
  have heV : F 2 partitionTwoOnes =
      (8 / ((4 * τ / β) * (4 * τ / β - 1 / (β / 2)))) *
        ((τ / ((β / 2 + 1) * 2)) * ((τ - 1) / (β / 2))) := by
    have hh := partitionTwoVertical_hooks (β / 2)
    dsimp only at hh
    simp [F, generalizedRising, rising, Finset.prod_range_succ, cells_partitionTwoVertical,
      Finset.prod_insert, hh.1, hh.2]
    field_simp
    ring
  have h0 : (∑ p : Nat.Partition 0, F 0 p) = 1 := by simp [he0]
  have h1 : (∑ p : Nat.Partition 1, F 1 p) = -2 := by simp [he1]
  have h2 : (∑ p : Nat.Partition 2, F 2 p) =
      F 2 (Nat.Partition.indiscrete 2) + F 2 partitionTwoOnes := by
    rw [univ_partitionTwo]
    simp [Finset.sum_insert, partitionTwo_ne]
  have houter (G : ℕ → ℝ) : (∑ k ∈ Finset.range 3, G k) = G 0 + G 1 + G 2 := by
    simp [Finset.sum_range_succ]
  unfold evenMomentFormula
  norm_num only [pow_one, Nat.mul_one, Nat.cast_one, mul_one]
  change (-1 : ℝ) * (∑ k ∈ Finset.range 3, ∑ p : Nat.Partition k, F k p) = _
  rw [houter, h0, h1, h2, heH, heV]
  field_simp
  ring_nf
  field_simp [hτB.ne']
  ring

/-- Corollary 1.2 follows from convergence and the even-moment formula. -/
theorem corollary1_2_of_evenMoments (hm : Theorem1_1EvenMoments) : Corollary1_2 := by
  intro β δ s h hβ hδ hs hτ hh hht
  obtain ⟨X, hX, _, hXConv⟩ := theorem1_1Convergence β hβ
  let τ : ℝ := s + δ
  let μ := X (τ : ℂ)
  have hτ0 : 0 < τ := by dsimp [τ]; linarith
  have hτa : -(1 / 2 : ℝ) < (τ : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hμ := hX (τ : ℂ) hτa
  have hpair := hXConv s h (δ : ℂ) (by simpa only [Complex.ofReal_re] using hδ) hs
    (by simpa only [Complex.ofReal_re] using hτ0) hh
    (by simpa only [Complex.ofReal_re] using hht)
  rw [← Complex.ofReal_add] at hpair
  refine ⟨μ, hμ, ?_, hpair.2⟩
  have hτone : ((1 : ℕ) : ℝ) - 1 / 2 < τ := by
    norm_num
    exact hτ
  obtain ⟨hi2, hm2⟩ := hm β τ 1 μ hβ hτone hμ
  simp only [Nat.mul_one] at hi2 hm2
  have hM2 : 0 < ∫ x : ℝ, x ^ (2 : ℕ) ∂(μ : Measure ℝ) := by
    rw [hm2, evenMomentFormula_one hβ (show 1 / 2 < τ from hτ)]
    have hτ' : 0 < 2 * τ - 1 := by linarith
    positivity
  have hposμ : 0 < (μ : Measure ℝ) (Function.support (fun x : ℝ => x ^ (2 : ℕ))) :=
    (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg x) hi2).mp hM2
  have hsupport : Function.support (fun x : ℝ => x ^ (2 : ℕ)) ⊆ Function.support (absPower (2 * h)) := by
    intro x hx
    have hx' : x ≠ 0 := fun h => hx (by simp [h])
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hx') _).ne'
  have hM : 0 < ∫ x, absPower (2 * h) x ∂(μ : Measure ℝ) :=
    (integral_pos_iff_support_of_nonneg (fun x => Real.rpow_nonneg (abs_nonneg x) _)
      hpair.1).mpr (hposμ.trans_le (measure_mono hsupport))
  unfold circularLimit normalizationConstant
  positivity

end CircJacMoments

end
