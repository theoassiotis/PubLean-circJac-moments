module

public import CircJacMoments.LaguerreReciprocalDensity
public import CircJacMoments.LaguerreFiniteDifference

/-! The passage from the corrected finite Jack identity (40) to (36).
The finite integral evaluation is an explicit input. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter OrbitalBetaRandomEntire
open scoped BigOperators Topology

namespace CircJacMoments

def laguerreJackWeight (β ν : ℝ) {r : ℕ} (p : Nat.Partition r) : ℝ :=
  let κ := YoungDiagram.ofPartition p
  (∏ b ∈ κ.cells, (hookProduct (2 / β) κ b)⁻¹) *
    ∏ j ∈ Finset.range (κ.colLen 0),
      Real.Gamma (ν + β / 2 * j + 1 - κ.rowLen j) / Real.Gamma (ν + β / 2 * j + 1)

def laguerreFiniteJackFormula (N : ℕ) (β ν : ℝ) (r : ℕ) : ℝ :=
  (r.factorial : ℝ) * (2 / β) ^ r * ∑ p : Nat.Partition r,
    (∏ b ∈ (YoungDiagram.ofPartition p).cells, ((2 / β) * (b.2 : ℝ) + (N : ℝ) - b.1)) *
      laguerreJackWeight β ν p

private theorem laguerreFiniteJackFormula_zero_rank (β ν : ℝ) (r : ℕ) :
    laguerreFiniteJackFormula 0 β ν r = (0 : ℝ) ^ r := by
  cases r with
  | zero =>
    have hc (p : Nat.Partition 0) : (YoungDiagram.ofPartition p).cells = ∅ :=
      Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition p)
    have hl (p : Nat.Partition 0) : (YoungDiagram.ofPartition p).colLen 0 = 0 := by
      rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, hc]
      simp
    simp [laguerreFiniteJackFormula, laguerreJackWeight, hc, hl]
  | succ r =>
    unfold laguerreFiniteJackFormula
    rw [zero_pow (by omega : r + 1 ≠ 0)]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro p _
    have hc : (YoungDiagram.ofPartition p).cells.Nonempty :=
      Finset.card_pos.mp (by simp)
    obtain ⟨b, hb⟩ := hc
    have hcorner : (0, 0) ∈ (YoungDiagram.ofPartition p).cells :=
      (YoungDiagram.ofPartition p).up_left_mem (Nat.zero_le b.1) (Nat.zero_le b.2) hb
    rw [Finset.prod_eq_zero hcorner (by simp), zero_mul]

/-- The corrected finite reciprocal-trace formula (40), in labelled law
normalization and at positive rank. -/
def LaguerreFiniteJackMoments : Prop :=
  ∀ (N : ℕ) (β ν : ℝ) (r : ℕ), 0 < N → 0 < β → (r : ℝ) - 1 < ν →
    (∫ x : Tuple N, reciprocalTrace x ^ r ∂laguerreLaw N β ν) =
      laguerreFiniteJackFormula N β ν r

/-- Inserting the finite Jack formula into the polarization sum leaves
the leading coefficient of each box polynomial. -/
theorem finiteDifference_laguerreFiniteJackFormula (β ν : ℝ) (r : ℕ) :
    (1 / (r.factorial : ℝ)) * ∑ k ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ (r - k) * (r.choose k : ℝ) * laguerreFiniteJackFormula k β ν r =
        laguerreLimitFormula β ν r := by
  let c : ℝ := (r.factorial : ℝ) * (2 / β) ^ r
  let A (k : ℕ) : ℝ := (-1 : ℝ) ^ (r - k) * (r.choose k : ℝ)
  let B (k : ℕ) (p : Nat.Partition r) : ℝ :=
    ∏ b ∈ (YoungDiagram.ofPartition p).cells, ((2 / β) * (b.2 : ℝ) + (k : ℝ) - b.1)
  let W (p : Nat.Partition r) := laguerreJackWeight β ν p
  have hswap :
      (∑ k ∈ Finset.range (r + 1), A k * (c * ∑ p : Nat.Partition r, B k p * W p)) =
        c * ∑ p : Nat.Partition r, (∑ k ∈ Finset.range (r + 1), A k * B k p) * W p := by
    calc
      _ = c * ∑ k ∈ Finset.range (r + 1), ∑ p : Nat.Partition r, A k * (B k p * W p) := by
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_sum]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
  have hbox (p : Nat.Partition r) :
      (∑ k ∈ Finset.range (r + 1), A k * B k p) = (r.factorial : ℝ) :=
    sum_forwardDifference_laguerreBoxProduct p (2 / β)
  change (1 / (r.factorial : ℝ)) *
    (∑ k ∈ Finset.range (r + 1), A k * (c * ∑ p : Nat.Partition r, B k p * W p)) =
      c * ∑ p : Nat.Partition r, W p
  rw [hswap]
  simp_rw [hbox, ← Finset.mul_sum]
  have hfac : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp

theorem integral_laguerreTraceLimitLaw_pow_eq_formula (ht : LaguerreReciprocalTraceTransport)
    (hJ : LaguerreFiniteJackMoments) (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) (r : ℕ) (hr : (r : ℝ) - 1 < ν.value) :
    Integrable (fun x : ℝ => x ^ r) (laguerreTraceLimitLaw β hβ ν : Measure ℝ) ∧
      (∫ x, x ^ r ∂(laguerreTraceLimitLaw β hβ ν : Measure ℝ)) =
        laguerreLimitFormula β ν.value r := by
  let V := inverseLaguerreTraceLimitLaw β hβ ν
  have hd : Measurable (fun x : ℝ => x / 2) := measurable_id.div_const _
  have hp : Measurable (fun x : ℝ => x ^ r) := measurable_id.pow_const r
  obtain ⟨hi, heq⟩ := integral_inverseLaguerreTraceLimitLaw_pow_eq_finiteMoments
    β hβ ν r (by linarith)
  have hInt : Integrable (fun x : ℝ => (x / 2) ^ r) (V : Measure ℝ) := by
    simpa only [div_pow] using hi.div_const ((2 : ℝ) ^ r)
  have hrow (k : ℕ) :
      (∫ a : OV.InterlacingArray, (a.row k).sum ^ r
          ∂(nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray)) /
          (2 : ℝ) ^ r =
        ∫ x : Tuple k, reciprocalTrace x ^ r ∂laguerreLaw k β ν.value := by
    have ha : Measurable (fun a : OV.InterlacingArray => (a.row k).sum / 2) :=
      (measurable_nativeRowSum.comp (OV.InterlacingArray.measurable_row k)).div_const _
    have he := congrArg (fun μ : Measure ℝ => ∫ x : ℝ, x ^ r ∂μ) (ht k β hβ ν)
    rw [integral_map (measurable_reciprocalTrace k).aemeasurable hp.aestronglyMeasurable,
      integral_map ha.aemeasurable hp.aestronglyMeasurable] at he
    simpa only [div_pow, integral_div] using he.symm
  rw [laguerreTraceLimitLaw, ProbabilityMeasure.toMeasure_map]
  refine ⟨(integrable_map_measure hp.aestronglyMeasurable hd.aemeasurable).2 hInt, ?_⟩
  rw [integral_map hd.aemeasurable hp.aestronglyMeasurable]
  simp only [div_pow, integral_div, heq]
  rw [mul_div_assoc, Finset.sum_div]
  apply Eq.trans _ (finiteDifference_laguerreFiniteJackFormula β ν.value r)
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_div_assoc, hrow k]
  congr 1
  rcases k with _ | k
  · rw [← hrow 0, laguerreFiniteJackFormula_zero_rank]
    cases r <;> simp [OV.Tuple.sum]
  · exact hJ _ β ν.value r (Nat.succ_pos _) hβ hr

/-- Proposition 5.1, with the finite transport and finite Jack formula as
explicit inputs. -/
theorem proposition5_1_of_finite_inputs (ht : LaguerreReciprocalTraceTransport)
    (hJ : LaguerreFiniteJackMoments) : Proposition5_1 := by
  intro β hβ
  let Y (ν : ℝ) := if hν : -(1 : ℝ) < ν then laguerreTraceLimitLaw β hβ ⟨ν, hν⟩
    else laguerreTraceLimitLaw β hβ ⟨0, by norm_num⟩
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro ν hν
    simp only [Y, dite_eq_left hν]
    exact ⟨isLaguerreLimit_laguerreTraceLimitLaw ht β hβ ⟨ν, hν⟩,
      ae_laguerreTraceLimitLaw_nonneg β hβ ⟨ν, hν⟩⟩
  · intro ν r hν hr hrt
    have hν' : -(1 : ℝ) < ν := by linarith
    simp only [Y, dite_eq_left hν']
    exact laguerreTraceLimitLaw_moments_tendsto ht β hβ ⟨ν, hν'⟩ hν hr hrt
  · intro ν r hr
    have hν : -(1 : ℝ) < ν := by linarith [Nat.cast_nonneg (α := ℝ) r]
    simp only [Y, dite_eq_left hν]
    exact integral_laguerreTraceLimitLaw_pow_eq_formula ht hJ β hβ ⟨ν, hν⟩ r hr

/-- With the reciprocal transport discharged, (40) is the only remaining
input to Proposition 5.1. -/
theorem proposition5_1_of_finiteJackMoments (hF : LaguerreFiniteJackMoments) :
    Proposition5_1 :=
  proposition5_1_of_finite_inputs laguerreReciprocalTraceTransport hF

end CircJacMoments

end
