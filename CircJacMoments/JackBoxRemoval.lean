module

public import CBetaE.JackOneBoxPieri
public import CircJacMoments.JackCNormalization

/-! Finite source signatures of a given degree and the inverse of the
one-box operation used in the pinned Jack Pieri rule. -/

@[expose] public section

open scoped BigOperators Classical

namespace CBetaE

noncomputable section

/-- Removing the last box of this row preserves the signature. -/
def Signature.CanLower {N : ℕ} (top : Signature N) (k : Fin N) : Prop :=
  0 < top.val k ∧ ∀ j : Fin N, k < j → top.val j < top.val k

/-- Remove one box from the given row. -/
def Signature.lower {N : ℕ} (top : Signature N) (k : Fin N) (hk : top.CanLower k) : Signature N :=
  ⟨fun j => top.val j - if j = k then 1 else 0, by
    intro i j hij
    by_cases hi : i = k
    · subst i
      by_cases hj : j = k
      · subst j
        rfl
      · have hlt : k < j := lt_of_le_of_ne hij (Ne.symm hj)
        have horig := hk.2 j hlt
        simpa [hj] using (Nat.le_sub_one_of_lt horig)
    · simp only [ite_eq_right hi, Nat.sub_zero]
      exact (Nat.sub_le _ _).trans (top.property hij)⟩

@[simp] theorem Signature.lower_val {N : ℕ} (top : Signature N) (k : Fin N) (hk : top.CanLower k)
    (j : Fin N) : (top.lower k hk).val j = top.val j - if j = k then 1 else 0 := rfl

theorem Signature.canRaise_lower {N : ℕ} (top : Signature N) (k : Fin N) (hk : top.CanLower k) :
    (top.lower k hk).CanRaise k := by
  intro j hj
  rw [lower_val, lower_val, ite_eq_left rfl, ite_eq_right hj.ne, Nat.sub_zero]
  have hg := top.property hj.le
  have hp := hk.1
  omega

theorem Signature.canLower_raise {N : ℕ} (top : Signature N) (k : Fin N) (hk : top.CanRaise k) :
    (top.raise k hk).CanLower k := by
  constructor
  · simp
  · intro j hj
    simp only [raise_val, ite_eq_right hj.ne', add_zero, ite_true]
    exact Nat.lt_succ_of_le (top.property hj.le)

theorem Signature.raise_lower {N : ℕ} (top : Signature N) (k : Fin N) (hk : top.CanLower k) :
    (top.lower k hk).raise k (top.canRaise_lower k hk) = top := by
  apply Subtype.ext
  funext j
  rw [raise_val, lower_val]
  split_ifs with hj
  · subst j
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk.1.ne')
  · simp

theorem Signature.lower_raise {N : ℕ} (top : Signature N) (k : Fin N) (hk : top.CanRaise k) :
    (top.raise k hk).lower k (top.canLower_raise k hk) = top := by
  apply Subtype.ext
  funext j
  rw [lower_val, raise_val]
  exact Nat.add_sub_cancel _ _

theorem Signature.rowSum_lower_add_one {N : ℕ} (top : Signature N) (k : Fin N)
    (hk : top.CanLower k) : rowSum (top.lower k hk).val + 1 = rowSum top.val := by
  rw [← rowSum_raise (top.lower k hk) k (top.canRaise_lower k hk), top.raise_lower]

/-- The finite set of removable indices of a signature. -/
def Signature.LowerIndex {N : ℕ} (top : Signature N) := {k : Fin N // top.CanLower k}

instance {N : ℕ} (top : Signature N) : Finite top.LowerIndex := by
  unfold Signature.LowerIndex
  infer_instance

noncomputable instance {N : ℕ} (top : Signature N) : Fintype top.LowerIndex := Fintype.ofFinite _

private theorem Signature.LowerIndex.heq_of_val {N : ℕ} {a b : Signature N}
    (i : a.LowerIndex) (j : b.LowerIndex) (hab : a = b) (hij : i.val = j.val) : HEq i j := by
  subst b
  exact heq_of_eq (Subtype.ext hij)

/-- Padded nonnegative signatures of total degree `d`. -/
def SignatureOfDegree (N d : ℕ) := {top : Signature N // rowSum top.val = d}

instance (N d : ℕ) : Finite (SignatureOfDegree N d) := by
  let enc (top : SignatureOfDegree N d) (i : Fin N) : Fin (d + 1) :=
    ⟨top.val.val i, by
      have hi : top.val.val i ≤ rowSum top.val.val :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (top.val.val j)) (Finset.mem_univ i)
      rw [top.property] at hi
      exact Nat.lt_succ_of_le hi⟩
  apply Finite.of_injective enc
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun he i)

noncomputable instance (N d : ℕ) : Fintype (SignatureOfDegree N d) := Fintype.ofFinite _

/-- The addable edge at level `d` and its removable edge at level `d+1`. -/
def signatureRaiseLowerEquiv (N d : ℕ) :
    (Σ a : SignatureOfDegree N d, a.val.RaiseIndex) ≃
      (Σ b : SignatureOfDegree N (d + 1), b.val.LowerIndex) where
  toFun a := ⟨⟨a.2.raised, (a.1.val.rowSum_raise a.2.val a.2.property).trans (by rw [a.1.property])⟩,
    ⟨a.2.val, a.1.val.canLower_raise a.2.val a.2.property⟩⟩
  invFun b := ⟨⟨b.1.val.lower b.2.val b.2.property, by
    have hs := b.1.val.rowSum_lower_add_one b.2.val b.2.property
    rw [b.1.property] at hs
    omega⟩,
    ⟨b.2.val, b.1.val.canRaise_lower b.2.val b.2.property⟩⟩
  left_inv a := by
    apply Sigma.ext
    · exact Subtype.ext (a.1.val.lower_raise a.2.val a.2.property)
    · apply Signature.RaiseIndex.heq_of_val
      · exact a.1.val.lower_raise a.2.val a.2.property
      · rfl
  right_inv b := by
    apply Sigma.ext
    · exact Subtype.ext (b.1.val.raise_lower b.2.val b.2.property)
    · apply Signature.LowerIndex.heq_of_val
      · exact b.1.val.raise_lower b.2.val b.2.property
      · rfl

end
end CBetaE
