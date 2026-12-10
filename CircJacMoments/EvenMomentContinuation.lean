module

public import CircJacMoments.Targets
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The partition side of equation (7) as a holomorphic function of the
complex inverse-temperature parameter. The powers of beta in the
generalized rising factor cancel one first-hook factor per box. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace CircJacMoments

def evenFirstHook (β : ℂ) (κ : YoungDiagram) (b : ℕ × ℕ) : ℂ :=
  β * (((arm κ b : ℝ) + 1) / 2 : ℝ) + (leg κ b : ℂ)

def evenSecondHook (β : ℂ) (κ : YoungDiagram) (b : ℕ × ℕ) : ℂ :=
  β * ((arm κ b : ℝ) / 2 : ℝ) + ((leg κ b : ℂ) + 1)

def evenGeneralizedDenom (β : ℂ) (τ : ℝ) (b : ℕ × ℕ) : ℂ :=
  β * (b.2 : ℂ) + ((4 * τ - 2 * (b.1 : ℝ) : ℝ) : ℂ)

def evenNumerator (β : ℂ) (τ : ℝ) (b : ℕ × ℕ) : ℂ :=
  β * ((b.2 : ℝ) / 2 : ℝ) + ((τ - (b.1 : ℝ) : ℝ) : ℂ)

def evenFirstHookRatio (β : ℂ) (κ : YoungDiagram) (b : ℕ × ℕ) : ℂ :=
  if leg κ b = 0 then 2 / ((arm κ b : ℂ) + 1) else β / evenFirstHook β κ b

def evenComplexBox (β : ℂ) (τ : ℝ) (κ : YoungDiagram) (b : ℕ × ℕ) : ℂ :=
  evenFirstHookRatio β κ b *
    (evenNumerator β τ b / evenSecondHook β κ b / evenGeneralizedDenom β τ b)

/-- The pole-free extension to the closed right half-plane of the partition
sum on the right side of (7). -/
def evenMomentFormulaComplex (β : ℂ) (τ : ℝ) (h : ℕ) : ℂ :=
  (-1 : ℂ) ^ h * ∑ k ∈ Finset.range (2 * h + 1), ∑ p : Nat.Partition k,
    let κ := YoungDiagram.ofPartition p
    (rising (-(2 * (h : ℝ))) k : ℂ) * (2 : ℂ) ^ k *
      ∏ b ∈ κ.cells, evenComplexBox β τ κ b

private theorem evenBox_row_lt {k : ℕ} (p : Nat.Partition k) {b : ℕ × ℕ}
    (hb : b ∈ (YoungDiagram.ofPartition p).cells) : b.1 < k := by
  let κ := YoungDiagram.ofPartition p
  have hb' : (b.1, b.2) ∈ κ := by simpa [κ] using hb
  have hlt := YoungDiagram.mem_iff_lt_colLen.mp hb'
  have hle : κ.colLen b.2 ≤ κ.card := by
    rw [YoungDiagram.colLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact (hlt.trans_le hle).trans_eq (YoungDiagram.card_ofPartition p)

private theorem evenGeneralizedDenom_const_pos {τ : ℝ} {h k : ℕ}
    (hτ : (h : ℝ) - 1 / 2 < τ) (hk : k ≤ 2 * h)
    (p : Nat.Partition k) {b : ℕ × ℕ} (hb : b ∈ (YoungDiagram.ofPartition p).cells) :
    0 < 4 * τ - 2 * (b.1 : ℝ) := by
  have hrow : b.1 + 1 ≤ 2 * h := (evenBox_row_lt p hb).trans_le hk
  have hrow' : (b.1 : ℝ) + 1 ≤ 2 * (h : ℝ) := by exact_mod_cast hrow
  linarith

private theorem evenFirstHook_re (β : ℂ) (κ : YoungDiagram) (b : ℕ × ℕ) :
    (evenFirstHook β κ b).re = β.re * (((arm κ b : ℝ) + 1) / 2) + (leg κ b : ℝ) := by
  simp [evenFirstHook, Complex.mul_re]

private theorem evenSecondHook_re (β : ℂ) (κ : YoungDiagram) (b : ℕ × ℕ) :
    (evenSecondHook β κ b).re = β.re * ((arm κ b : ℝ) / 2) + ((leg κ b : ℝ) + 1) := by
  simp [evenSecondHook, Complex.mul_re]

private theorem evenGeneralizedDenom_re (β : ℂ) (τ : ℝ) (b : ℕ × ℕ) :
    (evenGeneralizedDenom β τ b).re = β.re * (b.2 : ℝ) + (4 * τ - 2 * (b.1 : ℝ)) := by
  simp [evenGeneralizedDenom, Complex.mul_re]

private theorem evenFirstHook_ne_zero {β : ℂ} (hβ : 0 ≤ β.re) (κ : YoungDiagram) (b : ℕ × ℕ)
    (hl : leg κ b ≠ 0) : evenFirstHook β κ b ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  rw [Complex.zero_re, evenFirstHook_re] at hr
  have hl' : 0 < (leg κ b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
  have hn : 0 ≤ β.re * (((arm κ b : ℝ) + 1) / 2) := by positivity
  linarith

private theorem evenSecondHook_ne_zero {β : ℂ} (hβ : 0 ≤ β.re)
    (κ : YoungDiagram) (b : ℕ × ℕ) : evenSecondHook β κ b ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  rw [Complex.zero_re, evenSecondHook_re] at hr
  have hn : 0 ≤ β.re * ((arm κ b : ℝ) / 2) := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) (leg κ b)]

private theorem evenGeneralizedDenom_ne_zero {β : ℂ} (hβ : 0 ≤ β.re)
    (τ : ℝ) (b : ℕ × ℕ) (hb : 0 < 4 * τ - 2 * (b.1 : ℝ)) :
    evenGeneralizedDenom β τ b ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  rw [Complex.zero_re, evenGeneralizedDenom_re] at hr
  have hn : 0 ≤ β.re * (b.2 : ℝ) := by positivity
  linarith

private theorem differentiableAt_evenComplexBox {β : ℂ} (hβ : 0 ≤ β.re) (τ : ℝ)
    (κ : YoungDiagram) (b : ℕ × ℕ) (hb : 0 < 4 * τ - 2 * (b.1 : ℝ)) :
    DifferentiableAt ℂ (fun z => evenComplexBox z τ κ b) β := by
  have hratio : DifferentiableAt ℂ (fun z => evenFirstHookRatio z κ b) β := by
    unfold evenFirstHookRatio
    split
    · exact differentiableAt_const _
    · rename_i hl
      exact differentiableAt_id.div (by unfold evenFirstHook; fun_prop)
        (evenFirstHook_ne_zero hβ κ b hl)
  have hnum : DifferentiableAt ℂ (fun z => evenNumerator z τ b) β := by
    unfold evenNumerator
    fun_prop
  have hh : DifferentiableAt ℂ (fun z => evenSecondHook z κ b) β := by
    unfold evenSecondHook
    fun_prop
  have hg : DifferentiableAt ℂ (fun z => evenGeneralizedDenom z τ b) β := by
    unfold evenGeneralizedDenom
    fun_prop
  exact hratio.mul ((hnum.div hh (evenSecondHook_ne_zero hβ κ b)).div hg
    (evenGeneralizedDenom_ne_zero hβ τ b hb))

/-- All denominators in the partition formula are nonzero on the closed
half-plane after the hook cancellation. -/
theorem differentiableAt_evenMomentFormulaComplex {β : ℂ} (hβ : 0 ≤ β.re)
    {τ : ℝ} {h : ℕ} (hτ : (h : ℝ) - 1 / 2 < τ) :
    DifferentiableAt ℂ (fun z => evenMomentFormulaComplex z τ h) β := by
  unfold evenMomentFormulaComplex
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro k hk
  apply DifferentiableAt.fun_sum
  intro p _
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_finsetProd
  intro b hb
  have hk' : k ≤ 2 * h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact differentiableAt_evenComplexBox hβ τ _ b (evenGeneralizedDenom_const_pos hτ hk' p hb)

theorem differentiableOn_evenMomentFormulaComplex {τ : ℝ} {h : ℕ}
    (hτ : (h : ℝ) - 1 / 2 < τ) :
    DifferentiableOn ℂ (fun z => evenMomentFormulaComplex z τ h) {z : ℂ | 0 < z.re} :=
  fun _ hz => (differentiableAt_evenMomentFormulaComplex (le_of_lt hz) hτ).differentiableWithinAt

theorem continuousOn_evenMomentFormulaComplex {τ : ℝ} {h : ℕ}
    (hτ : (h : ℝ) - 1 / 2 < τ) :
    ContinuousOn (fun z => evenMomentFormulaComplex z τ h) {z : ℂ | 0 ≤ z.re} :=
  fun _ hz => (differentiableAt_evenMomentFormulaComplex hz hτ).continuousAt.continuousWithinAt

@[simp] theorem evenMomentFormulaComplex_zero (β : ℂ) (τ : ℝ) :
    evenMomentFormulaComplex β τ 0 = 1 := by
  have hcells (p : Nat.Partition 0) : (YoungDiagram.ofPartition p).cells = ∅ :=
    Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition p)
  simp [evenMomentFormulaComplex, rising, hcells]

theorem hookProduct_pos {α : ℝ} (hα : 0 < α) (κ : YoungDiagram) (b : ℕ × ℕ) :
    0 < hookProduct α κ b := by
  unfold hookProduct
  positivity

private theorem generalizedRising_box_eq {β : ℝ} (hβ : 0 < β) (τ : ℝ) (b : ℕ × ℕ) :
    4 * τ / β - (b.1 : ℝ) / (β / 2) + b.2 =
      (4 * τ - 2 * (b.1 : ℝ) + β * (b.2 : ℝ)) / β := by
  field_simp

theorem generalizedRising_partition_ne_zero {β τ : ℝ} {h k : ℕ} (hβ : 0 < β)
    (hτ : (h : ℝ) - 1 / 2 < τ) (hk : k ≤ 2 * h) (p : Nat.Partition k) :
    generalizedRising (β / 2) (4 * τ / β) (YoungDiagram.ofPartition p) ≠ 0 := by
  unfold generalizedRising
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  rw [generalizedRising_box_eq hβ]
  have h := evenGeneralizedDenom_const_pos hτ hk p hb
  positivity

private theorem evenFirstHookRatio_ofReal {β : ℝ} (hβ : 0 < β) (κ : YoungDiagram)
    (b : ℕ × ℕ) :
    evenFirstHookRatio (β : ℂ) κ b = (β : ℂ) / evenFirstHook (β : ℂ) κ b := by
  by_cases hl : leg κ b = 0
  · have hbc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have ha : ((arm κ b : ℂ) + 1) ≠ 0 := by
      have ha' : 0 < (arm κ b : ℝ) + 1 := by positivity
      exact_mod_cast ha'.ne'
    rw [evenFirstHookRatio, ite_eq_left hl, evenFirstHook, hl, Nat.cast_zero, add_zero]
    push_cast
    field_simp
  · simp only [evenFirstHookRatio, ite_eq_right hl]

private theorem evenComplexBox_ofReal {β : ℝ} (hβ : 0 < β) (τ : ℝ)
    (κ : YoungDiagram) (b : ℕ × ℕ) (hG : 0 < 4 * τ - 2 * (b.1 : ℝ)) :
    evenComplexBox (β : ℂ) τ κ b =
      ((((β / 2 * (b.2 : ℝ) + τ - b.1) / hookProduct (β / 2) κ b) /
        (4 * τ / β - (b.1 : ℝ) / (β / 2) + b.2) : ℝ) : ℂ) := by
  unfold evenComplexBox
  rw [evenFirstHookRatio_ofReal hβ, generalizedRising_box_eq hβ]
  unfold evenFirstHook evenSecondHook evenNumerator evenGeneralizedDenom hookProduct
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj]
  have hB : 0 < β * (((arm κ b : ℝ) + 1) / 2) + (leg κ b : ℝ) := by positivity
  have hB' : 0 < β / 2 * ((arm κ b : ℝ) + 1) + (leg κ b : ℝ) := by positivity
  have hC : 0 < β * ((arm κ b : ℝ) / 2) + ((leg κ b : ℝ) + 1) := by positivity
  have hC' : 0 < β / 2 * (arm κ b : ℝ) + (leg κ b : ℝ) + 1 := by positivity
  have hD : 0 < β * (b.2 : ℝ) + (4 * τ - 2 * (b.1 : ℝ)) := by positivity
  have hD' : 0 < 4 * τ - 2 * (b.1 : ℝ) + β * (b.2 : ℝ) := by positivity
  field_simp
  ring

/-- Agreement with the real partition sum for positive inverse
temperature. -/
theorem evenMomentFormulaComplex_ofReal {β τ : ℝ} {h : ℕ} (hβ : 0 < β)
    (hτ : (h : ℝ) - 1 / 2 < τ) :
    evenMomentFormulaComplex (β : ℂ) τ h = (evenMomentFormula β τ h : ℂ) := by
  unfold evenMomentFormulaComplex evenMomentFormula
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro p _
  let κ := YoungDiagram.ofPartition p
  change _ = ((_ : ℂ) * (2 : ℂ) ^ k) /
    (generalizedRising (β / 2) (4 * τ / β) κ : ℂ) *
      ∏ b ∈ κ.cells, (↑(β / 2 * (b.2 : ℝ) + τ - b.1) / ↑(hookProduct (β / 2) κ b) : ℂ)
  unfold generalizedRising
  rw [Complex.ofReal_prod, div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  have hk' : k ≤ 2 * h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [evenComplexBox_ofReal hβ τ κ b (evenGeneralizedDenom_const_pos hτ hk' p hb)]
  push_cast
  rfl

private theorem one_le_norm_evenSecondHook {β : ℂ} (hβ : 0 ≤ β.re)
    (κ : YoungDiagram) (b : ℕ × ℕ) : 1 ≤ ‖evenSecondHook β κ b‖ := by
  calc
    1 ≤ (evenSecondHook β κ b).re := by
      rw [evenSecondHook_re]
      have h : 0 ≤ β.re * ((arm κ b : ℝ) / 2) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) (leg κ b)]
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

private theorem evenGeneralizedDenom_const_le_norm {β : ℂ} (hβ : 0 ≤ β.re)
    (τ : ℝ) (b : ℕ × ℕ) : 4 * τ - 2 * (b.1 : ℝ) ≤ ‖evenGeneralizedDenom β τ b‖ := by
  calc
    _ ≤ (evenGeneralizedDenom β τ b).re := by
      rw [evenGeneralizedDenom_re]
      exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

private theorem norm_evenFirstHookRatio_le {β : ℂ} (hβ : 0 ≤ β.re)
    (κ : YoungDiagram) (b : ℕ × ℕ) :
    ‖evenFirstHookRatio β κ b‖ ≤ 2 * (1 + ‖β‖) := by
  unfold evenFirstHookRatio
  split
  · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hn : 1 ≤ ‖(arm κ b : ℂ) + 1‖ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact (div_le_self (by norm_num) hn).trans (by linarith [norm_nonneg β])
  · rename_i hl
    rw [norm_div]
    have hn : 1 ≤ ‖evenFirstHook β κ b‖ := by
      calc
        1 ≤ (evenFirstHook β κ b).re := by
          rw [evenFirstHook_re]
          have hL : (1 : ℝ) ≤ (leg κ b : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hl
          exact hL.trans (le_add_of_nonneg_left (by positivity))
        _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    exact (div_le_self (norm_nonneg β) hn).trans (by linarith [norm_nonneg β])

private theorem norm_evenNumerator_le (β : ℂ) (τ : ℝ) (b : ℕ × ℕ) :
    ‖evenNumerator β τ b‖ ≤ ((b.2 : ℝ) / 2 + |τ - (b.1 : ℝ)|) * (1 + ‖β‖) := by
  unfold evenNumerator
  calc
    _ ≤ ‖β * (((b.2 : ℝ) / 2 : ℝ) : ℂ)‖ + ‖((τ - (b.1 : ℝ) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖β‖ * ((b.2 : ℝ) / 2) + |τ - (b.1 : ℝ)| := by
      rw [norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      nlinarith only [show 0 ≤ (b.2 : ℝ) / 2 by positivity,
        mul_nonneg (abs_nonneg (τ - (b.1 : ℝ))) (norm_nonneg β)]

private def evenBoxConstant (τ : ℝ) (b : ℕ × ℕ) : ℝ :=
  (2 * ((b.2 : ℝ) / 2 + |τ - (b.1 : ℝ)|)) / (4 * τ - 2 * (b.1 : ℝ))

private theorem evenBoxConstant_nonneg (τ : ℝ) (b : ℕ × ℕ)
    (hb : 0 < 4 * τ - 2 * (b.1 : ℝ)) : 0 ≤ evenBoxConstant τ b := by
  unfold evenBoxConstant
  positivity

private theorem norm_evenComplexBox_le {β : ℂ} (hβ : 0 ≤ β.re) (τ : ℝ)
    (κ : YoungDiagram) (b : ℕ × ℕ) (hb : 0 < 4 * τ - 2 * (b.1 : ℝ)) :
    ‖evenComplexBox β τ κ b‖ ≤ evenBoxConstant τ b * (1 + ‖β‖) ^ 2 := by
  let T := ((b.2 : ℝ) / 2 + |τ - (b.1 : ℝ)|) * (1 + ‖β‖)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hS := one_le_norm_evenSecondHook hβ κ b
  have hD := evenGeneralizedDenom_const_le_norm hβ τ b
  have hDN : 0 < ‖evenGeneralizedDenom β τ b‖ := hb.trans_le hD
  have hmid : ‖evenNumerator β τ b‖ / ‖evenSecondHook β κ b‖ /
      ‖evenGeneralizedDenom β τ b‖ ≤ T / (4 * τ - 2 * (b.1 : ℝ)) := by
    calc
      _ ≤ T / ‖evenGeneralizedDenom β τ b‖ := div_le_div_of_nonneg_right
        ((div_le_self (norm_nonneg _) hS).trans (norm_evenNumerator_le β τ b)) hDN.le
      _ ≤ _ := div_le_div_of_nonneg_left hT hb hD
  rw [evenComplexBox, norm_mul, norm_div, norm_div]
  calc
    _ ≤ (2 * (1 + ‖β‖)) * (T / (4 * τ - 2 * (b.1 : ℝ))) :=
      mul_le_mul (norm_evenFirstHookRatio_le hβ κ b) hmid (by positivity) (by positivity)
    _ = _ := by dsimp [T, evenBoxConstant]; ring

/-- The partition side of (7) has polynomial growth on the closed
right half-plane. The degree bound counts at most two factors of beta
per box, and each partition has at most `2*h` boxes. -/
theorem evenMomentFormulaComplex_polynomial_growth {τ : ℝ} {h : ℕ}
    (hτ : (h : ℝ) - 1 / 2 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℂ, 0 ≤ β.re →
      ‖evenMomentFormulaComplex β τ h‖ ≤ C * (1 + ‖β‖) ^ (4 * h) := by
  let A (k : ℕ) : ℂ := (rising (-(2 * (h : ℝ))) k : ℂ) * (2 : ℂ) ^ k
  let B (k : ℕ) (p : Nat.Partition k) : ℝ :=
    ‖A k‖ * ∏ b ∈ (YoungDiagram.ofPartition p).cells, evenBoxConstant τ b
  have hB {k : ℕ} (hk : k ≤ 2 * h) (p : Nat.Partition k) : 0 ≤ B k p := by
    apply mul_nonneg (norm_nonneg _)
    exact Finset.prod_nonneg fun b hb => evenBoxConstant_nonneg τ b
      (evenGeneralizedDenom_const_pos hτ hk p hb)
  refine ⟨∑ k ∈ Finset.range (2 * h + 1), ∑ p : Nat.Partition k, B k p, ?_, ?_⟩
  · exact Finset.sum_nonneg fun _ hk =>
      Finset.sum_nonneg fun p _ => hB (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) p
  intro β hβ
  let Q : ℝ := 1 + ‖β‖
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (norm_nonneg _)
  let F (k : ℕ) (p : Nat.Partition k) : ℂ :=
    A k * ∏ b ∈ (YoungDiagram.ofPartition p).cells,
      evenComplexBox β τ (YoungDiagram.ofPartition p) b
  have hterm {k : ℕ} (hk : k ≤ 2 * h) (p : Nat.Partition k) :
      ‖F k p‖ ≤ B k p * Q ^ (4 * h) := by
    let κ := YoungDiagram.ofPartition p
    have hcard : κ.cells.card = k := YoungDiagram.card_ofPartition p
    change ‖A k * ∏ b ∈ κ.cells, evenComplexBox β τ κ b‖ ≤ _
    rw [norm_mul, Complex.norm_prod]
    calc
      _ ≤ ‖A k‖ * ∏ b ∈ κ.cells, evenBoxConstant τ b * Q ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
          (norm_nonneg _)
        intro b hb
        exact norm_evenComplexBox_le hβ τ κ b (evenGeneralizedDenom_const_pos hτ hk p hb)
      _ = B k p * Q ^ (2 * k) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, ← pow_mul]
        dsimp [B, κ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by omega)) (hB hk p)
  change ‖(-1 : ℂ) ^ h * ∑ k ∈ Finset.range (2 * h + 1), ∑ p : Nat.Partition k, F k p‖ ≤ _
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ ∑ k ∈ Finset.range (2 * h + 1), ∑ p : Nat.Partition k, ‖F k p‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ k ∈ Finset.range (2 * h + 1), ∑ p : Nat.Partition k, B k p * Q ^ (4 * h) :=
      Finset.sum_le_sum fun _ hk => Finset.sum_le_sum
        fun p _ => hterm (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) p
    _ = _ := by simp only [← Finset.sum_mul]; rfl

end CircJacMoments

end
