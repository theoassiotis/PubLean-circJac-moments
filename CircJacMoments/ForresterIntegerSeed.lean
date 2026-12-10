module

public import CircJacMoments.HuaPickrellNormalization
public import CircJacMoments.HuaPickrellRationality
import CircJacMoments.EvenMomentContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer slice of Theorem 2.4 that seeds (34). The Forrester limit is
the explicit input. The identification of its prefactor and the removal of
the restriction on the number of rows are checked here. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace CircJacMoments

noncomputable section

/-- The Gamma prefactor in (11), with `j` running from one to `s`. -/
def forresterGammaPrefactor (β : ℝ) (s : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 s, Real.Gamma (2 * (j : ℝ) / β) /
    Real.Gamma (2 * ((s : ℝ) + (j : ℝ)) / β)

theorem forresterGammaPrefactor_pos {β : ℝ} (hβ : 0 < β) (s : ℕ) :
    0 < forresterGammaPrefactor β s := by
  unfold forresterGammaPrefactor
  apply Finset.prod_pos
  intro j hj
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

/-- A single partition term of (11), before the cosine factor. -/
def forresterPartitionTerm (β s : ℝ) (h k : ℕ) (p : Nat.Partition k) : ℝ :=
  let κ := YoungDiagram.ofPartition p
  rising (-(2 * (h : ℝ))) k * (2 : ℝ) ^ k / generalizedRising (β / 2) (4 * s / β) κ *
    ∏ b ∈ κ.cells, (β / 2 * (b.2 : ℝ) + s - b.1) / hookProduct (β / 2) κ b

/-- The partition sum in the integer specialization of (11). Its degree
cutoff is `2h` and it includes only partitions with at most `s` rows. -/
def forresterRestrictedPartitionSum (β : ℝ) (s h : ℕ) : ℝ :=
  (-1 : ℝ) ^ h * ∑ k ∈ Finset.range (2 * h + 1),
    ∑ p ∈ (Finset.univ : Finset (Nat.Partition k)).filter
      (fun p => (YoungDiagram.ofPartition p).colLen 0 ≤ s), forresterPartitionTerm β s h k p

/-- The integer-`h` slice of Forrester's limit, Theorem 2.4. The factor
`(-1)^h` from the cosine is included in `forresterRestrictedPartitionSum`. -/
def ForresterIntegerLimit : Prop :=
  ∀ (β : ℝ) (s h : ℕ), 0 < β → h ≤ s →
    Tendsto (fun N : ℕ => normalizedJointMoment N β 0 (s : ℝ) (h : ℝ)) atTop
      (𝓝 (forresterGammaPrefactor β s / (2 : ℝ) ^ (2 * h) *
        forresterRestrictedPartitionSum β s h))

/-- At integer `h`, the rising factorial kills every term of degree above `2h`. -/
theorem forresterPartitionTerm_eq_zero_above_degree (β s : ℝ) {h k : ℕ}
    (hk : 2 * h < k) (p : Nat.Partition k) : forresterPartitionTerm β s h k p = 0 := by
  have hRising : rising (-(2 * (h : ℝ))) k = 0 := by
    unfold rising
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hk)
    push_cast
    ring
  simp [forresterPartitionTerm, hRising]

private theorem forresterPartitionTerm_eq_zero_of_many_rows {β : ℝ} (hβ : 0 < β)
    {s h k : ℕ} (hhs : h ≤ s) (hk : k ≤ 2 * h) (p : Nat.Partition k)
    (hp : ¬ (YoungDiagram.ofPartition p).colLen 0 ≤ s) :
    forresterPartitionTerm β s h k p = 0 := by
  let κ := YoungDiagram.ofPartition p
  have hCell : (s, 0) ∈ κ.cells :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hp)
  have hNum : (∏ b ∈ κ.cells, (β / 2 * (b.2 : ℝ) + (s : ℝ) - b.1)) = 0 :=
    Finset.prod_eq_zero hCell (by simp)
  have hτ : (h : ℝ) - 1 / 2 < (s : ℝ) := by
    have hs : (h : ℝ) ≤ (s : ℝ) := by exact_mod_cast hhs
    linarith
  have hRising := generalizedRising_partition_ne_zero hβ hτ hk p
  have hHooks : (∏ b ∈ κ.cells, hookProduct (β / 2) κ b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => (hookProduct_pos (by positivity) κ b).ne'
  unfold forresterPartitionTerm
  change rising _ _ * _ / generalizedRising _ _ κ * _ = 0
  rw [Finset.prod_div_distrib, ← mul_div_mul_comm]
  apply (div_eq_iff (mul_ne_zero hRising hHooks)).mpr
  simp only [zero_mul]
  exact mul_eq_zero_of_right _ hNum

/-- At integer `τ = s`, every excluded partition has a zero numerator at
row `s`, column zero, while the generalized rising and hook factors are nonzero. -/
theorem forresterRestrictedPartitionSum_eq_evenMomentFormula {β : ℝ} (hβ : 0 < β)
    {s h : ℕ} (hhs : h ≤ s) :
    forresterRestrictedPartitionSum β s h = evenMomentFormula β s h := by
  classical
  unfold forresterRestrictedPartitionSum evenMomentFormula
  refine congrArg ((-1 : ℝ) ^ h * ·) ?_
  apply Finset.sum_congr rfl
  intro k hk
  let P : Finset (Nat.Partition k) := Finset.univ.filter
    (fun p => (YoungDiagram.ofPartition p).colLen 0 ≤ s)
  change (∑ p ∈ P, forresterPartitionTerm β s h k p) =
    ∑ p : Nat.Partition k, forresterPartitionTerm β s h k p
  apply Finset.sum_subset (Finset.subset_univ P)
  intro p _ hp
  exact forresterPartitionTerm_eq_zero_of_many_rows hβ hhs
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) p (fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- Comparing the zero-derivative moment identifies the checked normalisation
constant with the prefactor in Theorem 2.4. -/
theorem normalizationConstant_eq_forresterGammaPrefactor (hF : ForresterIntegerLimit)
    {β : ℝ} (hβ : 0 < β) (s : ℕ) :
    normalizationConstant β 0 (s : ℝ) = forresterGammaPrefactor β s := by
  have hN : Tendsto (fun N : ℕ => normalizedJointMoment N β 0 (s : ℝ) 0) atTop
      (𝓝 (normalizationConstant β 0 (s : ℝ))) := by
    have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
    simpa only [normalizedJointMoment, mul_zero, add_zero] using
      (proposition2_3 β 0 (s : ℝ) hβ (by norm_num) (by linarith) (by simpa using show -(1/2 : ℝ) < s by linarith)).2
  have hForrester := hF β s 0 hβ (Nat.zero_le s)
  rw [forresterRestrictedPartitionSum_eq_evenMomentFormula hβ (Nat.zero_le s),
    evenMomentFormula_zero] at hForrester
  simp only [Nat.mul_zero, pow_zero, div_one, mul_one, Nat.cast_zero] at hForrester
  exact tendsto_nhds_unique hN hForrester

/-- The integer `τ` seed in (34) for all positive β. Only the declared
Forrester integer limit is assumed. -/
theorem finiteTraceEvenMomentSum_eq_evenMomentFormula_of_forrester (hF : ForresterIntegerLimit)
    {β : ℝ} (hβ : 0 < β) {s h : ℕ} (hhs : h ≤ s) :
    finiteTraceEvenMomentSum β (s : ℝ) h = evenMomentFormula β (s : ℝ) h := by
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  by_cases hh : h = 0
  · subst h
    let _ := isProbabilityMeasure_huaPickrellLaw 0 hβ.le
      (show -(1 / 2 : ℝ) < ((s : ℝ) : ℂ).re by rw [Complex.ofReal_re]; linarith)
    simp [finiteTraceEvenMomentSum]
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hh) hhs)
  have hhs' : (h : ℝ) ≤ (s : ℝ) := by exact_mod_cast hhs
  obtain ⟨X, hWeak, _, hConv⟩ := theorem1_1Convergence β hβ
  let μ := X ((s : ℝ) : ℂ)
  have hc : Tendsto (fun N : ℕ => normalizedJointMoment N β 0 (s : ℝ) (h : ℝ)) atTop
      (𝓝 (circularLimit β 0 (s : ℝ) (h : ℝ) μ)) := by
    simpa only [μ, add_zero] using
      (hConv (s : ℝ) (h : ℝ) 0 (by norm_num) (by linarith) (by simpa using hs')
        (Nat.cast_nonneg h) (by simpa using show (h : ℝ) < (s : ℝ) + 1 / 2 by linarith)).2
  have hCompare := tendsto_nhds_unique hc (hF β s h hβ hhs)
  have hAbs (x : ℝ) : absPower (2 * (h : ℝ)) x = x ^ (2 * h) := by
    have he : Even (2 * h) := ⟨h, two_mul h⟩
    unfold absPower
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast, he.pow_abs]
  have hPow : (2 : ℝ) ^ (-2 * (h : ℝ)) = ((2 : ℝ) ^ (2 * h))⁻¹ := by
    rw [neg_mul, Real.rpow_neg two_pos.le, ← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← Nat.cast_mul, Real.rpow_natCast]
  have hw : IsHuaPickrellLimit β ((s : ℝ) : ℂ) μ :=
    hWeak _ (by rw [Complex.ofReal_re]; linarith)
  have hm := (integral_huaPickrellLimit_evenPow_eq_finiteTraceEvenMomentSum β (s : ℝ) hβ h
    (by linarith) μ hw).2
  rw [circularLimit, normalizationConstant_eq_forresterGammaPrefactor hF hβ s, hPow,
    forresterRestrictedPartitionSum_eq_evenMomentFormula hβ hhs, div_eq_mul_inv] at hCompare
  simp_rw [hAbs, hm] at hCompare
  exact mul_left_cancel₀
    (mul_ne_zero (forresterGammaPrefactor_pos hβ s).ne' (inv_ne_zero (pow_ne_zero _ two_ne_zero))) hCompare

/-- The seed in the exact form required by the rational continuation in τ. -/
theorem forresterIntegerSeed (hF : ForresterIntegerLimit) :
    ∀ m h n : ℕ, 0 < m → h ≤ n → finiteTraceEvenMomentSum (2 * (m : ℝ)) n h =
      evenMomentFormula (2 * (m : ℝ)) n h := by
  intro m h n hm hhn
  exact finiteTraceEvenMomentSum_eq_evenMomentFormula_of_forrester hF (by positivity) hhn

end

end CircJacMoments
