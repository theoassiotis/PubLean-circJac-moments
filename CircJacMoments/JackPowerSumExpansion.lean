module

public import CircJacMoments.JackDualHookRatio
public import CircJacMoments.JackPartitionSignatures

/-! Recover the C-normalized power-sum expansion (2.36) by induction
from the pinned one-box Pieri rule and the dual hook removal identity. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace CircJacMoments

noncomputable section

open CBetaE

private theorem signatureOfDegree_zero_eq {N : ℕ} (a : SignatureOfDegree N 0) :
    a.val = constantSignature N 0 := by
  apply Subtype.ext
  funext i
  change a.val.val i = 0
  apply Nat.eq_zero_of_le_zero
  have hi : a.val.val i ≤ rowSum a.val.val :=
    single_le_sum (fun j _ => Nat.zero_le (a.val.val j)) (mem_univ i)
  exact hi.trans_eq a.property

private theorem spectralDualHook_constantSignature_zero (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    spectralDualHook θ (constantSignature N 0) = 1 := by
  have he : jackDiagramSignature N (⊥ : YoungDiagram) = constantSignature N 0 := by
    apply Subtype.ext
    funext i
    change (⊥ : YoungDiagram).rowLen i.val = 0
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, YoungDiagram.cells_bot]
    simp
  have hrows : (⊥ : YoungDiagram).colLen 0 ≤ N := by
    by_contra! h
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)
  rw [← he, spectralDualHook_jackDiagramSignature _ hrows hθ, YoungDiagram.cells_bot, prod_empty]

private theorem jackPolynomial_power_sum_signature (N d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)) ^ d =
      ∑ a : SignatureOfDegree N d,
        MvPolynomial.C ((d.factorial : ℝ) / spectralDualHook θ a.val) * jackPolynomial θ hθ a.val := by
  let Xsum : MvPolynomial (Fin N) ℝ := ∑ i : Fin N, MvPolynomial.X i
  let P (a : Signature N) := jackPolynomial θ hθ a
  change Xsum ^ d = ∑ a : SignatureOfDegree N d,
    MvPolynomial.C ((d.factorial : ℝ) / spectralDualHook θ a.val) * P a.val
  induction d with
  | zero =>
    let z : SignatureOfDegree N 0 := ⟨constantSignature N 0, by simp [rowSum, constantSignature]⟩
    have he : ∀ a : SignatureOfDegree N 0, a = z := fun a => Subtype.ext (signatureOfDegree_zero_eq a)
    rw [pow_zero, Fintype.sum_eq_single z]
    · change 1 = MvPolynomial.C ((Nat.factorial 0 : ℝ) / spectralDualHook θ (constantSignature N 0)) *
        jackPolynomial θ hθ (constantSignature N 0)
      rw [spectralDualHook_constantSignature_zero N hθ, jackPolynomial_constantSignature hθ]
      simp
    · intro a ha
      exact (ha (he a)).elim
  | succ d ih =>
    let A (e : Σ a : SignatureOfDegree N d, a.val.RaiseIndex) : MvPolynomial (Fin N) ℝ :=
      MvPolynomial.C ((d.factorial : ℝ) / spectralDualHook θ e.1.val *
        oneBoxHookProduct θ e.1.val e.2.val) * P e.2.raised
    let B (e : Σ b : SignatureOfDegree N (d + 1), b.val.LowerIndex) : MvPolynomial (Fin N) ℝ :=
      MvPolynomial.C ((d.factorial : ℝ) / spectralDualHook θ (e.1.val.lower e.2.val e.2.property) *
        oneBoxHookProduct θ (e.1.val.lower e.2.val e.2.property) e.2.val) * P e.1.val
    calc
      _ = Xsum * ∑ a : SignatureOfDegree N d, MvPolynomial.C
          ((d.factorial : ℝ) / spectralDualHook θ a.val) * P a.val := by rw [pow_succ', ih]
      _ = ∑ e, A e := by
        rw [Finset.mul_sum, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_left_comm]
        change MvPolynomial.C ((d.factorial : ℝ) / spectralDualHook θ a.val) *
          ((∑ i : Fin N, MvPolynomial.X i) * jackPolynomial θ hθ a.val) = _
        rw [jackPolynomial_pieri_oneBox θ hθ a.val, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [A, P]
        rw [map_mul, mul_assoc]
      _ = ∑ e, B e := by
        refine Fintype.sum_equiv (signatureRaiseLowerEquiv N d) A B fun e => ?_
        change MvPolynomial.C ((d.factorial : ℝ) / spectralDualHook θ e.1.val *
            oneBoxHookProduct θ e.1.val e.2.val) * P e.2.raised =
          MvPolynomial.C ((d.factorial : ℝ) /
            spectralDualHook θ (e.2.raised.lower e.2.val (e.1.val.canLower_raise e.2.val e.2.property)) *
            oneBoxHookProduct θ (e.2.raised.lower e.2.val
              (e.1.val.canLower_raise e.2.val e.2.property)) e.2.val) * P e.2.raised
        unfold Signature.RaiseIndex.raised
        rw [Signature.lower_raise]
      _ = _ := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [B]
        rw [← Finset.sum_mul, ← map_sum]
        congr 2
        calc
          _ = (d.factorial : ℝ) * ∑ k : b.val.LowerIndex,
              (spectralDualHook θ (b.val.lower k.val k.property))⁻¹ *
                oneBoxHookProduct θ (b.val.lower k.val k.property) k.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [div_eq_mul_inv, mul_assoc]
          _ = _ := by
            rw [sum_spectralDualHook_inverse_mul_oneBoxHook hθ, b.property, Nat.factorial_succ,
              Nat.cast_mul, mul_div_assoc, mul_comm (d.factorial : ℝ)]
            ring

/-- The C-normalized finite Jack expansion of `(x₁ + ⋯ + x_N)^r`
for the pinned monic branching convention and every positive parameter. -/
theorem jackPowerSumExpansion : JackPowerSumExpansion := by
  intro N r θ hθ x
  have hP := jackPolynomial_power_sum_signature N r hθ
  let v : Fin N → ℂ := fun i => x i
  let ev := MvPolynomial.eval₂Hom Complex.ofRealHom v
  have h := congrArg ev hP
  simp only [ev, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, eval₂_jackPolynomial] at h
  change (∑ i, (x i : ℂ)) ^ r = _
  rw [h]
  calc
    _ = ∑ a : SignatureOfDegree N r,
        (jackCScale θ (signatureOfDegreeEquivPartitions N r a).val : ℂ) *
        jackEvaluation θ hθ
          (jackDiagramSignature N (YoungDiagram.ofPartition (signatureOfDegreeEquivPartitions N r a).val)) v := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [jackCScale_eq_factorial_div_spectralDualHook hθ _ (signatureOfDegreeEquivPartitions N r a).property,
        jackDiagramSignature_ofPartition_signatureOfDegreeEquivPartitions]
      rfl
    _ = ∑ p : ↥(jackPartitions N r), (jackCScale θ p.val : ℂ) *
        jackEvaluation θ hθ (jackDiagramSignature N (YoungDiagram.ofPartition p.val)) v :=
      Equiv.sum_comp (signatureOfDegreeEquivPartitions N r)
        (fun p => (jackCScale θ p.val : ℂ) *
          jackEvaluation θ hθ (jackDiagramSignature N (YoungDiagram.ofPartition p.val)) v)
    _ = _ := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (jackPartitions N r) (fun p : Nat.Partition r =>
        (jackCScale θ p : ℂ) * jackEvaluation θ hθ
          (jackDiagramSignature N (YoungDiagram.ofPartition p)) v)

end
end CircJacMoments
