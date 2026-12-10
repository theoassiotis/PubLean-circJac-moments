module

public import CircJacMoments.JackLoweringWeights
public import CBetaE.JackZeroStability
import CBetaE.PieriRationalKernel

/-! The Jack lowering coefficients are unchanged when a signature is
extended by a trailing zero. -/

@[expose] public section

open scoped BigOperators
open CBetaE Finset

namespace CircJacMoments

noncomputable section

/-- The normalized one-box Jack lowering coefficient on the spectral nodes. -/
def jackSpectralLoweringWeight {n : ℕ} (θ : ℝ) (top : Signature n) (i : Fin n) : ℝ :=
  signatureSpectralNode θ top i *
    ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (signatureSpectralNode θ top i - signatureSpectralNode θ top j - θ) /
        (signatureSpectralNode θ top i - signatureSpectralNode θ top j)

theorem sum_jackSpectralLoweringWeight {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) :
    (∑ i : top.LowerIndex, jackSpectralLoweringWeight θ top i.val) = (rowSum top.val : ℝ) :=
  sum_lowerIndex_signatureSpectralNode_weighted_lowering hθ top

private theorem signatureSpectralNode_snocZero_castSucc {n : ℕ} (θ : ℝ) (top : Signature n)
    (i : Fin n) :
    signatureSpectralNode θ top.snocZero i.castSucc = signatureSpectralNode θ top i + θ := by
  simp only [signatureSpectralNode, Signature.snocZero_castSucc, Fin.val_castSucc, Nat.add_sub_cancel]
  have h : n - i.val = (n - 1 - i.val) + 1 := by have := i.isLt; omega
  rw [h, Nat.cast_add, Nat.cast_one]
  ring

private theorem signatureSpectralNode_snocZero_last {n : ℕ} (θ : ℝ) (top : Signature n) :
    signatureSpectralNode θ top.snocZero (Fin.last n) = 0 := by
  simp [signatureSpectralNode]

theorem jackSpectralLoweringWeight_snocZero_castSucc {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (i : Fin n) :
    jackSpectralLoweringWeight θ top.snocZero i.castSucc =
      jackSpectralLoweringWeight θ top i := by
  classical
  unfold jackSpectralLoweringWeight
  rw [prod_univ_erase_eq_ite _ i.castSucc, prod_univ_erase_eq_ite _ i,
    Fin.prod_univ_castSucc]
  have hi : Fin.last n ≠ i.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_castSucc] at hv
    have := i.isLt
    omega
  have hp : 0 < signatureSpectralNode θ top i + θ := by
    unfold signatureSpectralNode
    positivity
  have hgap (j : Fin n) : signatureSpectralNode θ top i + θ -
      (signatureSpectralNode θ top j + θ) =
      signatureSpectralNode θ top i - signatureSpectralNode θ top j := by ring
  simp only [hi, ne_eq, not_false_eq_true, ite_true, Fin.castSucc_inj,
    signatureSpectralNode_snocZero_castSucc, signatureSpectralNode_snocZero_last,
    sub_zero, hgap, add_sub_cancel_right]
  field_simp [hp.ne']

end
end CircJacMoments

namespace CBetaE
namespace Signature

theorem canLower_snocZero_castSucc_iff {n : ℕ} (top : Signature n) (i : Fin n) :
    top.snocZero.CanLower i.castSucc ↔ top.CanLower i := by
  simp only [CanLower, snocZero_castSucc]
  constructor
  · rintro ⟨hpos, h⟩
    exact ⟨hpos, fun j hj => by simpa only [snocZero_castSucc] using h j.castSucc hj⟩
  · rintro ⟨hpos, h⟩
    refine ⟨hpos, fun j => Fin.lastCases ?_ (fun j => ?_) j⟩
    · intro _
      simpa only [snocZero_last]
    · intro hj
      simpa only [snocZero_castSucc] using h j hj

theorem not_canLower_snocZero_last {n : ℕ} (top : Signature n) :
    ¬ top.snocZero.CanLower (Fin.last n) := by
  simp [CanLower]

theorem lower_snocZero {n : ℕ} (top : Signature n) (i : Fin n) (hi : top.CanLower i) :
    top.snocZero.lower i.castSucc ((top.canLower_snocZero_castSucc_iff i).2 hi) =
      (top.lower i hi).snocZero := by
  apply Subtype.ext
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [lower_val, snocZero_last, snocZero_last]
    omega
  · simp only [lower_val, snocZero_castSucc, Fin.castSucc_inj]

/-- Removing a box before or after a trailing zero is appended uses
exactly the same removable indices. -/
noncomputable def lowerIndexSnocZeroEquiv {n : ℕ} (top : Signature n) :
    top.LowerIndex ≃ top.snocZero.LowerIndex :=
  Equiv.ofBijective
    (fun i => ⟨i.val.castSucc, (top.canLower_snocZero_castSucc_iff i.val).2 i.property⟩)
    (by
      constructor
      · intro i j h
        apply Subtype.ext
        have hv := congrArg Subtype.val h
        simpa only [Fin.castSucc_inj] using hv
      · intro j
        have hj : j.val ≠ Fin.last n := fun he => top.not_canLower_snocZero_last (he ▸ j.property)
        have hcast : ∃ i : Fin n, i.castSucc = j.val := by
          refine Fin.lastCases ?_ (fun i => ?_) j.val hj
          · exact fun hh => (hh rfl).elim
          · intro _
            exact ⟨i, rfl⟩
        obtain ⟨i, hi⟩ := hcast
        refine ⟨⟨i, (top.canLower_snocZero_castSucc_iff i).mp (hi.symm ▸ j.property)⟩, ?_⟩
        exact Subtype.ext hi)

@[simp] theorem lowerIndexSnocZeroEquiv_apply_val {n : ℕ} (top : Signature n)
    (i : top.LowerIndex) :
    (top.lowerIndexSnocZeroEquiv i).val = i.val.castSucc := rfl

end Signature
end CBetaE
