module

public import CircJacMoments.ForresterIntegerSeed
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecificLimits.Basic

/-! The coefficientwise confluent limit (2.49)–(2.50) of Forrester v1.
Only the finitely many degrees contributing to an even derivative are
needed for the integer slice of Theorem 2.4. -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace CircJacMoments

noncomputable section

/-- Partitions of size `k` that can occur in `s` Jack variables. -/
def forresterPartitions (s k : ℕ) : Finset (Nat.Partition k) :=
  Finset.univ.filter fun p => (YoungDiagram.ofPartition p).colLen 0 ≤ s

/-- The Jack specialization divided by its denominator Pochhammer factor.
The factorial and powers of the Jack parameter in the specialization have
been combined with the power-series normalization and argument. -/
def forresterJackTerm (β : ℝ) (s : ℕ) {k : ℕ} (p : Nat.Partition k) : ℝ :=
  let κ := YoungDiagram.ofPartition p
  (∏ b ∈ κ.cells, (β / 2 * (b.2 : ℝ) + s - b.1) / hookProduct (β / 2) κ b) /
    generalizedRising (β / 2) (4 * (s : ℝ) / β) κ

/-- Coefficient of `t^k` in the finite Jack factor after (tmapsto t/N)
in (2.49). -/
def forresterScaledJackCoefficient (N : ℕ) (β : ℝ) (s k : ℕ) : ℝ :=
  (-2 : ℝ) ^ k * ∑ p ∈ forresterPartitions s k,
    (generalizedRising (β / 2) (-(N : ℝ)) (YoungDiagram.ofPartition p) / (N : ℝ) ^ k) *
      forresterJackTerm β s p

/-- Coefficient of degree `k` in the confluent Jack factor (2.50). -/
def forresterLimitJackCoefficient (β : ℝ) (s k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * ∑ p ∈ forresterPartitions s k, forresterJackTerm β s p

/-- Coefficient of degree `r` after multiplication by the exponential
factor `exp (-t)` in the scaled positive-side characteristic function. -/
def forresterScaledCharacteristicCoefficient (N : ℕ) (β : ℝ) (s r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1),
    (-1 : ℝ) ^ (r - k) / ((r - k).factorial : ℝ) * forresterScaledJackCoefficient N β s k

private theorem negativePochhammer_zero_of_wide {N : ℕ} (α : ℝ) (κ : YoungDiagram)
    (hw : N < κ.rowLen 0) : generalizedRising α (-(N : ℝ)) κ = 0 := by
  have hcell : (0, N) ∈ κ.cells := YoungDiagram.mem_iff_lt_rowLen.mpr hw
  unfold generalizedRising
  exact Finset.prod_eq_zero hcell (by simp)

private theorem youngDiagram_card_le_rectangle (κ : YoungDiagram) {s N : ℕ}
    (hs : κ.colLen 0 ≤ s) (hN : κ.rowLen 0 ≤ N) : κ.cells.card ≤ s * N := by
  have hsubset : κ.cells ⊆ (Finset.range s).product (Finset.range N) := by
    rintro ⟨i, j⟩ hij
    have hc : (i, j) ∈ κ := YoungDiagram.mem_cells _ |>.mp hij
    have hrow := YoungDiagram.mem_iff_lt_colLen.mp (κ.up_left_mem le_rfl (Nat.zero_le j) hc)
    have hcol := YoungDiagram.mem_iff_lt_rowLen.mp (κ.up_left_mem (Nat.zero_le i) le_rfl hc)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hrow.trans_le hs), Finset.mem_range.mpr (hcol.trans_le hN)⟩
  simpa using Finset.card_le_card hsubset

theorem forresterScaledJackCoefficient_eq_zero_of_degree_lt (N : ℕ) (β : ℝ)
    {s k : ℕ} (hsk : s * N < k) : forresterScaledJackCoefficient N β s k = 0 := by
  unfold forresterScaledJackCoefficient
  rw [Finset.sum_eq_zero, mul_zero]
  intro p hp
  have hs : (YoungDiagram.ofPartition p).colLen 0 ≤ s := (Finset.mem_filter.mp hp).2
  have hw : N < (YoungDiagram.ofPartition p).rowLen 0 := by
    by_contra! hN
    have hc := youngDiagram_card_le_rectangle (YoungDiagram.ofPartition p) hs hN
    change (YoungDiagram.ofPartition p).card ≤ s * N at hc
    rw [YoungDiagram.card_ofPartition p] at hc
    exact (not_le_of_gt hsk) hc
  rw [negativePochhammer_zero_of_wide _ _ hw, zero_div, zero_mul]

theorem forresterJackDenominator_pos {β : ℝ} (hβ : 0 < β) {s k : ℕ}
    {p : Nat.Partition k} (hp : p ∈ forresterPartitions s k) :
    0 < generalizedRising (β / 2) (4 * (s : ℝ) / β) (YoungDiagram.ofPartition p) := by
  let κ := YoungDiagram.ofPartition p
  have hs : κ.colLen 0 ≤ s := (Finset.mem_filter.mp hp).2
  unfold generalizedRising
  apply Finset.prod_pos
  rintro ⟨i, j⟩ hij
  have hc : (i, j) ∈ κ := YoungDiagram.mem_cells _ |>.mp hij
  have hi : i < s := (YoungDiagram.mem_iff_lt_colLen.mp
    (κ.up_left_mem le_rfl (Nat.zero_le j) hc)).trans_le hs
  have hi' : (i : ℝ) < (s : ℝ) := by exact_mod_cast hi
  have hdiff : 0 < 4 * (s : ℝ) - 2 * i := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have he : 4 * (s : ℝ) / β - (i : ℝ) / (β / 2) + j =
      (4 * (s : ℝ) - 2 * i) / β + j := by
    field_simp
  rw [he]
  exact add_pos_of_pos_of_nonneg (div_pos hdiff hβ) (Nat.cast_nonneg j)

private theorem tendsto_normalized_negativePochhammer (α : ℝ) (κ : YoungDiagram) :
    Tendsto (fun N : ℕ => generalizedRising α (-(N : ℝ)) κ / (N : ℝ) ^ κ.cells.card)
      atTop (𝓝 ((-1 : ℝ) ^ κ.cells.card)) := by
  let C (b : ℕ × ℕ) : ℝ := - (b.1 : ℝ) / α + b.2
  have hProduct := tendsto_finsetProd κ.cells fun b _ =>
    (tendsto_const_div_atTop_nhds_zero_nat (C b)).const_add (-1 : ℝ)
  simp only [add_zero, Finset.prod_const] at hProduct
  refine hProduct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold generalizedRising
  rw [← Finset.prod_const, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold C
  field_simp
  ring

theorem tendsto_forresterScaledJackCoefficient (β : ℝ) (s k : ℕ) :
    Tendsto (fun N => forresterScaledJackCoefficient N β s k) atTop
      (𝓝 (forresterLimitJackCoefficient β s k)) := by
  have ht (p : Nat.Partition k) :
      Tendsto (fun N : ℕ =>
        (generalizedRising (β / 2) (-(N : ℝ)) (YoungDiagram.ofPartition p) / (N : ℝ) ^ k) *
          forresterJackTerm β s p)
        atTop (𝓝 ((-1 : ℝ) ^ k * forresterJackTerm β s p)) := by
    simpa only [YoungDiagram.card_ofPartition p] using
      (tendsto_normalized_negativePochhammer (β / 2) (YoungDiagram.ofPartition p)).mul_const
        (forresterJackTerm β s p)
  have h := (tendsto_finsetSum (forresterPartitions s k) fun p _ => ht p).const_mul ((-2 : ℝ) ^ k)
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow] at h
  norm_num only [neg_mul, one_mul, neg_neg] at h
  exact h

private theorem rising_neg_nat_eq_factorials {r k : ℕ} (hk : k ≤ r) :
    rising (-(r : ℝ)) k = (-1 : ℝ) ^ k * ((r.factorial : ℝ) / ((r - k).factorial : ℝ)) := by
  have he (x : ℝ) (n : ℕ) : rising x n = (ascPochhammer ℝ n).eval x := by
    induction n with
    | zero => simp [rising]
    | succ n ih =>
      rw [rising, Finset.prod_range_succ, ← rising, ih, ascPochhammer_succ_right]
      simp
  rw [he, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    neg_pow, one_pow, mul_one]
  congr 1
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast (mul_comm (r.descFactorial k) ((r - k).factorial)).trans
    (Nat.factorial_mul_descFactorial hk)

private theorem even_neg_one_pow_sub {h k : ℕ} (hk : k ≤ 2 * h) :
    (-1 : ℝ) ^ (2 * h - k) = (-1 : ℝ) ^ k := by
  apply mul_right_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0))
  rw [← pow_add, Nat.sub_add_cancel hk, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    one_pow, ← mul_pow]
  norm_num

/-- The confluent coefficients and the exponential give the restricted
partition sum in Theorem 2.4 after multiplication by the even derivative's
factorial and Fourier sign. -/
theorem tendsto_forresterScaledCharacteristic_even (β : ℝ) (s h : ℕ) :
    Tendsto (fun N : ℕ => (-1 : ℝ) ^ h * ((2 * h).factorial : ℝ) *
      forresterScaledCharacteristicCoefficient N β s (2 * h))
      atTop (𝓝 (forresterRestrictedPartitionSum β s h)) := by
  let r := 2 * h
  let D (k : ℕ) : ℝ := (-1 : ℝ) ^ (r - k) / ((r - k).factorial : ℝ)
  have ht := (tendsto_finsetSum (Finset.range (r + 1)) fun k _ =>
    (tendsto_forresterScaledJackCoefficient β s k).const_mul (D k)).const_mul
      ((-1 : ℝ) ^ h * (r.factorial : ℝ))
  have hlim : ((-1 : ℝ) ^ h * (r.factorial : ℝ)) *
      (∑ k ∈ Finset.range (r + 1), D k * forresterLimitJackCoefficient β s k) =
      forresterRestrictedPartitionSum β s h := by
    unfold forresterRestrictedPartitionSum
    dsimp only [forresterLimitJackCoefficient]
    rw [mul_assoc, Finset.mul_sum]
    refine congrArg ((-1 : ℝ) ^ h * ·) ?_
    apply Finset.sum_congr rfl
    intro k hk
    have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show (r.factorial : ℝ) * (D k * ((2 : ℝ) ^ k * ∑ p ∈ forresterPartitions s k,
        forresterJackTerm β s p)) =
        (r.factorial : ℝ) * D k * (2 : ℝ) ^ k *
          ∑ p ∈ forresterPartitions s k, forresterJackTerm β s p by ring,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    unfold forresterPartitionTerm forresterJackTerm D
    have hsign : (-1 : ℝ) ^ (r - k) = (-1 : ℝ) ^ k := even_neg_one_pow_sub hkr
    have hr : -(2 * (h : ℝ)) = - (r : ℝ) := by simp [r]
    rw [hsign, hr, rising_neg_nat_eq_factorials hkr]
    ring
  rw [hlim] at ht
  exact ht

end
end CircJacMoments
