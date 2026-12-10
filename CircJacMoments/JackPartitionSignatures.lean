module

public import CircJacMoments.JackBoxRemoval

/-! Reindexing the padded, fixed-degree signatures of the Jack Pieri rule
by the partitions in the finite-rank Jack sums. -/

@[expose] public section

open scoped BigOperators

namespace CircJacMoments

noncomputable section

/-- Regard a padded signature as the Young diagram with those row lengths. -/
def jackSignatureDiagram {N : ℕ} (top : CBetaE.Signature N) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn top.val) (by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, ge_iff_le]
    exact top.property hij.le)

@[simp] theorem jackSignatureDiagram_rowLen {N : ℕ} (top : CBetaE.Signature N) (i : Fin N) :
    (jackSignatureDiagram top).rowLen i.val = top.val i := by
  have hi : i.val < (List.ofFn top.val).length := List.length_ofFn ▸ i.isLt
  exact (YoungDiagram.rowLen_ofRowLens ⟨i.val, hi⟩).trans (by simp)

theorem jackSignatureDiagram_colLen_zero_le {N : ℕ} (top : CBetaE.Signature N) :
    (jackSignatureDiagram top).colLen 0 ≤ N := by
  by_contra! h
  have hc := YoungDiagram.mem_iff_lt_colLen.mpr h
  rw [jackSignatureDiagram, YoungDiagram.mem_ofRowLens] at hc
  obtain ⟨hN, _⟩ := hc
  simp at hN

private theorem rowLen_eq_zero_of_colLen_le (κ : YoungDiagram) {i : ℕ}
    (hi : κ.colLen 0 ≤ i) : κ.rowLen i = 0 := by
  by_contra! h
  have hb : (i, 0) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  exact (Nat.not_lt_of_ge hi) (YoungDiagram.mem_iff_lt_colLen.mp hb)

theorem jackSignatureDiagram_rowLen_eq_zero {N : ℕ} (top : CBetaE.Signature N) {i : ℕ}
    (hi : N ≤ i) : (jackSignatureDiagram top).rowLen i = 0 :=
  rowLen_eq_zero_of_colLen_le _ ((jackSignatureDiagram_colLen_zero_le top).trans hi)

@[simp] theorem jackDiagramSignature_jackSignatureDiagram {N : ℕ} (top : CBetaE.Signature N) :
    jackDiagramSignature N (jackSignatureDiagram top) = top := by
  apply Subtype.ext
  funext i
  exact jackSignatureDiagram_rowLen top i

@[simp] theorem jackSignatureDiagram_jackDiagramSignature (κ : YoungDiagram) {N : ℕ}
    (hκ : κ.colLen 0 ≤ N) : jackSignatureDiagram (jackDiagramSignature N κ) = κ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < N
  · have h := jackSignatureDiagram_rowLen (jackDiagramSignature N κ) ⟨i, hi⟩
    change (jackSignatureDiagram (jackDiagramSignature N κ)).rowLen i = κ.rowLen i at h
    rw [h]
  · have hNi := Nat.le_of_not_gt hi
    rw [jackSignatureDiagram_rowLen_eq_zero _ hNi, rowLen_eq_zero_of_colLen_le κ (hκ.trans hNi)]

theorem rowSum_jackDiagramSignature (κ : YoungDiagram) {N : ℕ} (hκ : κ.colLen 0 ≤ N) :
    CBetaE.rowSum (jackDiagramSignature N κ).val = κ.card := by
  change (∑ i : Fin N, κ.rowLen i.val) = κ.card
  rw [Fin.sum_univ_eq_sum_range κ.rowLen N]
  calc
    _ = ∑ i ∈ Finset.range (κ.colLen 0), κ.rowLen i := by
      symm
      refine Finset.sum_subset (Finset.range_mono hκ) fun i _ hi => ?_
      exact rowLen_eq_zero_of_colLen_le κ (Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h))
    _ = _ := by
      rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
        Multiset.sum_coe, ← YoungDiagram.rowLens, YoungDiagram.sum_rowLens_eq_card]

@[simp] theorem jackSignatureDiagram_card {N : ℕ} (top : CBetaE.Signature N) :
    (jackSignatureDiagram top).card = CBetaE.rowSum top.val := by
  rw [← rowSum_jackDiagramSignature _ (jackSignatureDiagram_colLen_zero_le top),
    jackDiagramSignature_jackSignatureDiagram]

/-- Enforce the same rank and degree on padded signatures and on partitions. -/
def signatureOfDegreeEquivPartitions (N r : ℕ) :
    CBetaE.SignatureOfDegree N r ≃ {p : Nat.Partition r // p ∈ jackPartitions N r} where
  toFun top :=
    let κ := jackSignatureDiagram top.val
    let hcard : κ.card = r := (jackSignatureDiagram_card top.val).trans top.property
    ⟨κ.toPartition hcard, by
      simpa only [jackPartitions, Finset.mem_filter, Finset.mem_univ, true_and,
        YoungDiagram.ofPartition_toPartition] using jackSignatureDiagram_colLen_zero_le top.val⟩
  invFun p :=
    let κ := YoungDiagram.ofPartition p.val
    have hκ : κ.colLen 0 ≤ N := (Finset.mem_filter.mp p.property).2
    ⟨jackDiagramSignature N κ, (rowSum_jackDiagramSignature κ hκ).trans (YoungDiagram.card_ofPartition p.val)⟩
  left_inv top := by
    apply Subtype.ext
    have hcard : (jackSignatureDiagram top.val).card = r :=
      (jackSignatureDiagram_card top.val).trans top.property
    change jackDiagramSignature N (YoungDiagram.ofPartition
      ((jackSignatureDiagram top.val).toPartition hcard)) = top.val
    rw [YoungDiagram.ofPartition_toPartition, jackDiagramSignature_jackSignatureDiagram]
  right_inv p := by
    apply Subtype.ext
    apply YoungDiagram.equivPartition.symm.injective
    apply Subtype.ext
    have hκ : (YoungDiagram.ofPartition p.val).colLen 0 ≤ N :=
      (Finset.mem_filter.mp p.property).2
    have hcard : (jackSignatureDiagram (jackDiagramSignature N (YoungDiagram.ofPartition p.val))).card = r :=
      (jackSignatureDiagram_card _).trans
        ((rowSum_jackDiagramSignature _ hκ).trans (YoungDiagram.card_ofPartition p.val))
    change YoungDiagram.ofPartition ((jackSignatureDiagram
      (jackDiagramSignature N (YoungDiagram.ofPartition p.val))).toPartition hcard) =
        YoungDiagram.ofPartition p.val
    rw [YoungDiagram.ofPartition_toPartition, jackSignatureDiagram_jackDiagramSignature _ hκ]

@[simp] theorem signatureOfDegreeEquivPartitions_symm_val (N r : ℕ)
    (p : {p : Nat.Partition r // p ∈ jackPartitions N r}) :
    ((signatureOfDegreeEquivPartitions N r).symm p).val =
      jackDiagramSignature N (YoungDiagram.ofPartition p.val) := rfl

@[simp] theorem ofPartition_signatureOfDegreeEquivPartitions {N r : ℕ}
    (top : CBetaE.SignatureOfDegree N r) :
    YoungDiagram.ofPartition ((signatureOfDegreeEquivPartitions N r) top).val =
      jackSignatureDiagram top.val :=
  YoungDiagram.ofPartition_toPartition ((jackSignatureDiagram_card top.val).trans top.property)

@[simp] theorem jackDiagramSignature_ofPartition_signatureOfDegreeEquivPartitions {N r : ℕ}
    (top : CBetaE.SignatureOfDegree N r) :
    jackDiagramSignature N (YoungDiagram.ofPartition ((signatureOfDegreeEquivPartitions N r) top).val) =
      top.val := by
  simp

@[simp] theorem rowLen_ofPartition_signatureOfDegreeEquivPartitions {N r : ℕ}
    (top : CBetaE.SignatureOfDegree N r) (i : Fin N) :
    (YoungDiagram.ofPartition ((signatureOfDegreeEquivPartitions N r) top).val).rowLen i.val =
      top.val.val i := by
  simp

end
end CircJacMoments
