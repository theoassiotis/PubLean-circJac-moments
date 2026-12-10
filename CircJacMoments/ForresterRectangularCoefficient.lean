module

public import CircJacMoments.JackSquarefree
public import CircJacMoments.JackNormalizedLowering
public import CircJacMoments.JackPrincipalRaising
public import CircJacMoments.CircularJackRectangularTranslation
import Mathlib.Data.Finset.BooleanAlgebra
public import CircJacMoments.ForresterConfluentCoefficients

/-! Converting rectangular dual-Cauchy coefficients to the finite coefficient
in the confluent expansion. The hook parameter `α` is the reciprocal of the
branching parameter for the degree-`k` Jack factor. -/

@[expose] public section

open Finset CBetaE MvPolynomial
open scoped BigOperators Classical

namespace CircJacMoments

noncomputable section

/-- The product of the dual-Cauchy principal values, divided by the principal
value in the larger rank and by the monic lower hook. The squarefree
coefficient contributes a separate degree factorial. -/
def rectangularJackCoefficientSummand (N s : ℕ) (α : ℝ) (κ : YoungDiagram) : ℝ :=
  (jackPrincipalSignature α (jackDiagramSignature N κ.transpose) *
    jackPrincipalSignature α⁻¹ (jackDiagramSignature s κ)) /
    (jackPrincipalSignature α⁻¹ (jackDiagramSignature (2 * s) κ) *
      jackMonicHook α⁻¹ (jackDiagramSignature (2 * s) κ))

private theorem principal_diagramSignature_eq_box {r : ℕ} (θ : ℝ) (κ : YoungDiagram)
    (hκ : κ.colLen 0 ≤ r) :
    jackPrincipalSignature θ (jackDiagramSignature r κ) =
      ∏ b ∈ κ.cells, ((r : ℝ) + (1 / θ) * (b.2 : ℝ) - b.1) /
        ((1 / θ) * (arm κ b : ℝ) + leg κ b + 1) := by
  rw [jackPrincipalSignature, jackSignatureDiagram_jackDiagramSignature _ hκ]
  rfl

private theorem monicHook_diagramSignature_eq_box {r : ℕ} (θ : ℝ) (κ : YoungDiagram)
    (hκ : κ.colLen 0 ≤ r) :
    jackMonicHook θ (jackDiagramSignature r κ) =
      ∏ b ∈ κ.cells, ((1 / θ) * (arm κ b : ℝ) + leg κ b + 1) := by
  have hdiagram (top : Signature r) : top.diagram = jackSignatureDiagram top := rfl
  rw [jackMonicHook, hdiagram, jackSignatureDiagram_jackDiagramSignature _ hκ]

private theorem principal_transpose_eq_box {N : ℕ} (α : ℝ) (κ : YoungDiagram)
    (hκ : κ.rowLen 0 ≤ N) :
    jackPrincipalSignature α (jackDiagramSignature N κ.transpose) =
      ∏ b ∈ κ.cells, ((N : ℝ) + (1 / α) * (b.1 : ℝ) - b.2) /
        ((1 / α) * (leg κ b : ℝ) + arm κ b + 1) := by
  rw [principal_diagramSignature_eq_box α κ.transpose (by simpa using hκ)]
  refine Finset.prod_bij (fun b _ => b.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hb
    simpa only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk] using hb
  · intro b _ c _ h
    exact Prod.swap_injective h
  · intro b hb
    refine ⟨b.swap, ?_, Prod.swap_swap b⟩
    simpa only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap] using hb
  · rintro ⟨i, j⟩ _
    simp only [arm, leg, YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose, Prod.swap_prod_mk]

/-- A single rectangular coefficient with the two hook denominators assembled. -/
theorem rectangularJackCoefficientSummand_eq_partition_term {N s : ℕ} {α : ℝ}
    (hα : 0 < α) (κ : YoungDiagram) (hκs : κ.colLen 0 ≤ s) (hκN : κ.rowLen 0 ≤ N) :
    rectangularJackCoefficientSummand N s α κ =
      (-1 : ℝ) ^ κ.card * generalizedRising α (-(N : ℝ)) κ *
        ((∏ b ∈ κ.cells, (α * (b.2 : ℝ) + s - b.1) / hookProduct α κ b) /
          generalizedRising α (2 * (s : ℝ) / α) κ) := by
  have h2s : κ.colLen 0 ≤ 2 * s := hκs.trans (by omega)
  unfold rectangularJackCoefficientSummand
  rw [principal_transpose_eq_box α κ hκN,
    principal_diagramSignature_eq_box α⁻¹ κ hκs,
    principal_diagramSignature_eq_box α⁻¹ κ h2s,
    monicHook_diagramSignature_eq_box α⁻¹ κ h2s]
  simp only [one_div, inv_inv, generalizedRising, YoungDiagram.card]
  rw [← Finset.prod_const]
  simp_rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro ⟨i, j⟩ hij
  have hc : (i, j) ∈ κ := (YoungDiagram.mem_cells _).mp hij
  have hi : i < s :=
    (YoungDiagram.mem_iff_lt_colLen.mp (κ.up_left_mem le_rfl (Nat.zero_le j) hc)).trans_le hκs
  have hiR : (i : ℝ) < s := by exact_mod_cast hi
  have hsc : 0 < (s : ℝ) := (Nat.cast_nonneg i).trans_lt hiR
  have hlower : 0 < α * (arm κ (i, j) : ℝ) + leg κ (i, j) + 1 := by positivity
  have hupper : 0 < α * ((arm κ (i, j) : ℝ) + 1) + leg κ (i, j) := by positivity
  have htranspose : 0 < α⁻¹ * (leg κ (i, j) : ℝ) + arm κ (i, j) + 1 := by positivity
  have hsum : 0 < 2 * (s : ℝ) + α * (j : ℝ) - i := by
    have hj : 0 ≤ α * (j : ℝ) := by positivity
    linarith
  have hsum' : 0 < 2 * (s : ℝ) / α - (i : ℝ) / α + (j : ℝ) := by
    rw [show 2 * (s : ℝ) / α - (i : ℝ) / α + (j : ℝ) =
      (2 * (s : ℝ) + α * (j : ℝ) - i) / α by field_simp; ring]
    exact div_pos hsum hα
  unfold hookProduct
  dsimp only
  push_cast
  field_simp [hα.ne', hlower.ne', hupper.ne', htranspose.ne', hsum.ne', hsum'.ne']
  ring

/-- The partitions whose entire diagram lies in the finite rectangle. -/
def forresterRectangularPartitions (N s k : ℕ) : Finset (Nat.Partition k) :=
  (forresterPartitions s k).filter fun p => (YoungDiagram.ofPartition p).rowLen 0 ≤ N

/-- A partition outside the width bound contributes zero to the finite seed. -/
theorem forrester_partition_term_eq_zero_of_width_lt {N s k : ℕ} (β : ℝ)
    (p : Nat.Partition k) (hw : N < (YoungDiagram.ofPartition p).rowLen 0) :
    (generalizedRising (β / 2) (-(N : ℝ)) (YoungDiagram.ofPartition p) / (N : ℝ) ^ k) *
      forresterJackTerm β s p = 0 := by
  have hcell : (0, N) ∈ (YoungDiagram.ofPartition p).cells :=
    YoungDiagram.mem_iff_lt_rowLen.mpr hw
  have hP : generalizedRising (β / 2) (-(N : ℝ)) (YoungDiagram.ofPartition p) = 0 := by
    unfold generalizedRising
    exact Finset.prod_eq_zero hcell (by simp)
  rw [hP, zero_div, zero_mul]

/-- The scaled rectangular summand agrees with the literal finite Forrester term. -/
theorem scaled_rectangularJackCoefficientSummand {N s k : ℕ} {β : ℝ} (hβ : 0 < β)
    (p : Nat.Partition k) (hp : p ∈ forresterRectangularPartitions N s k) :
    (2 / (N : ℝ)) ^ k * rectangularJackCoefficientSummand N s (β / 2)
        (YoungDiagram.ofPartition p) =
      (-2 : ℝ) ^ k *
        ((generalizedRising (β / 2) (-(N : ℝ)) (YoungDiagram.ofPartition p) / (N : ℝ) ^ k) *
          forresterJackTerm β s p) := by
  have hα : 0 < β / 2 := by positivity
  let κ := YoungDiagram.ofPartition p
  have hκs : κ.colLen 0 ≤ s := (mem_filter.mp (mem_filter.mp hp).1).2
  have hκN : κ.rowLen 0 ≤ N := (mem_filter.mp hp).2
  have ht : 2 * (s : ℝ) / (β / 2) = 4 * (s : ℝ) / β := by field_simp; ring
  have hpow : (2 / (N : ℝ)) ^ k * (-1 : ℝ) ^ k = (-2 : ℝ) ^ k / (N : ℝ) ^ k := by
    rw [div_pow, div_mul_eq_mul_div, ← mul_pow]
    norm_num
  rw [rectangularJackCoefficientSummand_eq_partition_term hα κ hκs hκN,
    show κ.card = k from YoungDiagram.card_ofPartition p, ht]
  change (2 / (N : ℝ)) ^ k * ((-1 : ℝ) ^ k * generalizedRising (β / 2) (-(N : ℝ)) κ *
      forresterJackTerm β s p) = _
  rw [← mul_assoc, ← mul_assoc, hpow]
  simp only [div_eq_mul_inv]
  ring

/-- Finite rectangular dual-Cauchy coefficients, in the paper's normalization. -/
theorem forresterScaledJackCoefficient_eq_rectangular_sum {β : ℝ} (hβ : 0 < β)
    (N s k : ℕ) :
    forresterScaledJackCoefficient N β s k =
      (2 / (N : ℝ)) ^ k * ∑ p ∈ forresterRectangularPartitions N s k,
        rectangularJackCoefficientSummand N s (β / 2) (YoungDiagram.ofPartition p) := by
  let f (p : Nat.Partition k) :=
    (generalizedRising (β / 2) (-(N : ℝ)) (YoungDiagram.ofPartition p) / (N : ℝ) ^ k) *
      forresterJackTerm β s p
  have hs : (∑ p ∈ forresterRectangularPartitions N s k, f p) =
      ∑ p ∈ forresterPartitions s k, f p := by
    apply sum_filter_of_ne
    intro p _ hp
    by_contra! h
    exact hp (forrester_partition_term_eq_zero_of_width_lt β p h)
  unfold forresterScaledJackCoefficient
  change (-2 : ℝ) ^ k * (∑ p ∈ forresterPartitions s k, f p) = _
  rw [← hs, mul_sum, mul_sum]
  exact Finset.sum_congr rfl fun p hp => (scaled_rectangularJackCoefficientSummand hβ p hp).symm

private theorem boundedSignature_diagram_width {N s : ℕ} (a : BoundedSignature s N) :
    (jackSignatureDiagram a.val).rowLen 0 ≤ N := by
  by_cases hn : 0 < s
  · have h := jackSignatureDiagram_rowLen a.val (⟨0, hn⟩ : Fin s)
    exact h ▸ a.property _
  · have hs : s ≤ 0 := Nat.le_of_not_gt hn
    rw [jackSignatureDiagram_rowLen_eq_zero _ hs]
    exact Nat.zero_le N

private abbrev BoundedDegreeSignature (N s k : ℕ) :=
  {a : BoundedSignature s N // rowSum a.val.val = k}

private def boundedDegreeSignature_to_partition (N s k : ℕ) (a : BoundedDegreeSignature N s k) :
    ↥(forresterRectangularPartitions N s k) :=
  let p := signatureOfDegreeEquivPartitions s k ⟨a.val.val, a.property⟩
  ⟨p.val, by
    apply mem_filter.mpr
    refine ⟨p.property, ?_⟩
    change (YoungDiagram.ofPartition ((signatureOfDegreeEquivPartitions s k)
      ⟨a.val.val, a.property⟩).val).rowLen 0 ≤ N
    have hd := ofPartition_signatureOfDegreeEquivPartitions
      (⟨a.val.val, a.property⟩ : SignatureOfDegree s k)
    exact (congrArg (fun d : YoungDiagram => d.rowLen 0) hd).trans_le
      (boundedSignature_diagram_width a.val)⟩

private def boundedDegreeSignature_of_partition (N s k : ℕ) (p : ↥(forresterRectangularPartitions N s k)) :
    BoundedDegreeSignature N s k := by
  have hfit : p.val ∈ jackPartitions s k := (mem_filter.mp p.property).1
  let a := (signatureOfDegreeEquivPartitions s k).symm ⟨p.val, hfit⟩
  have hval : a.val = jackDiagramSignature s (YoungDiagram.ofPartition p.val) := rfl
  refine ⟨⟨a.val, fun i => ?_⟩, a.property⟩
  rw [hval]
  exact (YoungDiagram.rowLen_anti _ _ _ (Nat.zero_le i.val)).trans (mem_filter.mp p.property).2

private def boundedDegreeSignatureEquivPartitions (N s k : ℕ) :
    BoundedDegreeSignature N s k ≃ ↥(forresterRectangularPartitions N s k) where
  toFun := boundedDegreeSignature_to_partition N s k
  invFun := boundedDegreeSignature_of_partition N s k
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : SignatureOfDegree s k => z.val)
      ((signatureOfDegreeEquivPartitions s k).symm_apply_apply
        (⟨a.val.val, a.property⟩ : SignatureOfDegree s k))
  right_inv p := by
    apply Subtype.ext
    have hfit : p.val ∈ jackPartitions s k := (mem_filter.mp p.property).1
    exact congrArg (fun z : ↥(jackPartitions s k) => z.val)
      ((signatureOfDegreeEquivPartitions s k).apply_symm_apply (⟨p.val, hfit⟩ : ↥(jackPartitions s k)))

/-- Reindex the degree slice of the rectangular Jack expansion by partitions. -/
theorem sum_boundedSignature_degree_eq_rectangularPartitions {R : Type*} [AddCommMonoid R]
    (N s k : ℕ) (f : YoungDiagram → R) :
    (∑ a ∈ (univ : Finset (BoundedSignature s N)).filter (fun a => rowSum a.val.val = k),
      f (jackSignatureDiagram a.val)) =
      ∑ p ∈ forresterRectangularPartitions N s k, f (YoungDiagram.ofPartition p) := by
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  conv_rhs => rw [← Finset.sum_attach]
  rw [← Finset.univ_eq_attach]
  refine Fintype.sum_equiv (boundedDegreeSignatureEquivPartitions N s k)
    (fun a : BoundedDegreeSignature N s k => f (jackSignatureDiagram a.val.val))
    (fun p : ↥(forresterRectangularPartitions N s k) => f (YoungDiagram.ofPartition p.val)) ?_
  intro a
  change f (jackSignatureDiagram a.val.val) =
    f (YoungDiagram.ofPartition ((signatureOfDegreeEquivPartitions s k)
      (⟨a.val.val, a.property⟩ : SignatureOfDegree s k)).val)
  exact congrArg f (ofPartition_signatureOfDegreeEquivPartitions
    (⟨a.val.val, a.property⟩ : SignatureOfDegree s k)).symm

/-- The rectangular Jack expansion can be read directly in the degree slice of
its bounded-signature index set. -/
theorem forresterScaledJackCoefficient_eq_boundedSignature_sum {β : ℝ} (hβ : 0 < β)
    (N s k : ℕ) :
    forresterScaledJackCoefficient N β s k =
      (2 / (N : ℝ)) ^ k *
        ∑ a ∈ (univ : Finset (BoundedSignature s N)).filter (fun a => rowSum a.val.val = k),
          rectangularJackCoefficientSummand N s (β / 2) (jackSignatureDiagram a.val) := by
  rw [sum_boundedSignature_degree_eq_rectangularPartitions]
  exact forresterScaledJackCoefficient_eq_rectangular_sum hβ N s k

/-- The squarefree exponent has the requested total degree. -/
theorem jackSquarefreeExponent_degree {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    (jackSquarefreeExponent A).degree = A.card := by
  simp [jackSquarefreeExponent, map_sum]

private theorem coeff_normalizedJackPolynomial_squarefree {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (A : Finset (Fin n)) :
    (normalizedJackPolynomial θ hθ top).coeff (jackSquarefreeExponent A) =
      if A.card = rowSum top.val then (A.card.factorial : ℝ) /
        (jackPrincipalSignature θ top * jackMonicHook θ top) else 0 := by
  rw [normalizedJackPolynomial, coeff_C_mul]
  split_ifs with h
  · rw [jackPolynomial_coeff_squarefree hθ top A h]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [(isHomogeneous_jackPolynomial θ hθ top).coeff_eq_zero (by rwa [jackSquarefreeExponent_degree]), mul_zero]

/-- Extract the degree slice selected by any squarefree exponent from the
rectangular dual-Cauchy expansion at rank `2s`. -/
theorem coeff_rectangularDualCauchyExpansion {α : ℝ} (hα : 0 < α) (N s : ℕ)
    (A : Finset (Fin (2 * s))) :
    (∑ a : BoundedSignature s N,
        C (jackPrincipalSignature α⁻¹ a.val *
          jackPrincipalSignature α (a.val.conjugateIn N a.property)) *
          normalizedJackPolynomial α⁻¹ (inv_pos.mpr hα)
            (jackDiagramSignature (2 * s) (jackSignatureDiagram a.val))).coeff
          (jackSquarefreeExponent A) =
      (A.card.factorial : ℝ) *
        ∑ a ∈ (univ : Finset (BoundedSignature s N)).filter (fun a => rowSum a.val.val = A.card),
          rectangularJackCoefficientSummand N s α (jackSignatureDiagram a.val) := by
  have hwidth (a : Signature s) : (jackSignatureDiagram a).colLen 0 ≤ 2 * s :=
    (jackSignatureDiagram_colLen_zero_le a).trans (by omega)
  have hdeg (a : BoundedSignature s N) :
      rowSum (jackDiagramSignature (2 * s) (jackSignatureDiagram a.val)).val = rowSum a.val.val :=
    (rowSum_jackDiagramSignature (jackSignatureDiagram a.val) (hwidth a.val)).trans
      (jackSignatureDiagram_card a.val)
  have hs (a : BoundedSignature s N) :
      jackDiagramSignature s (jackSignatureDiagram a.val) = a.val :=
    jackDiagramSignature_jackSignatureDiagram a.val
  simp_rw [coeff_sum, coeff_C_mul, coeff_normalizedJackPolynomial_squarefree, hdeg,
    conjugateIn_eq_jackDiagramSignature_transpose, mul_ite, mul_zero, @eq_comm ℕ A.card]
  rw [← Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold rectangularJackCoefficientSummand
  rw [hs]
  simp only [div_eq_mul_inv]
  ring

/-- The squarefree coefficient of the rectangular expansion, with precisely the
finite trace scaling in Forrester's coefficient. -/
theorem scaled_coeff_rectangularDualCauchyExpansion {β : ℝ} (hβ : 0 < β) (N s : ℕ)
    (A : Finset (Fin (2 * s))) :
    (2 / (N : ℝ)) ^ A.card *
      ((∑ a : BoundedSignature s N,
        C (jackPrincipalSignature (β / 2)⁻¹ a.val *
          jackPrincipalSignature (β / 2) (a.val.conjugateIn N a.property)) *
          normalizedJackPolynomial (β / 2)⁻¹ (inv_pos.mpr (by positivity : 0 < β / 2))
            (jackDiagramSignature (2 * s) (jackSignatureDiagram a.val))).coeff
          (jackSquarefreeExponent A) / (A.card.factorial : ℝ)) =
      forresterScaledJackCoefficient N β s A.card := by
  rw [coeff_rectangularDualCauchyExpansion (by positivity : 0 < β / 2),
    mul_comm (A.card.factorial : ℝ), mul_div_cancel_right₀ _ (by positivity),
    forresterScaledJackCoefficient_eq_boundedSignature_sum hβ]

/-- The translated normalized rectangular Jack gives the finite Forrester
coefficient after the squarefree moment scaling. -/
theorem scaled_coeff_translate_normalizedJackPolynomial_rectangular {β : ℝ} (hβ : 0 < β)
    (N s : ℕ) (A : Finset (Fin (2 * s))) :
    (2 / (N : ℝ)) ^ A.card *
      ((eval₂Hom C (fun i => 1 + X i)
          (normalizedJackPolynomial (β / 2)⁻¹ (inv_pos.mpr (by positivity : 0 < β / 2))
            (rectangularSignature N s))).coeff (jackSquarefreeExponent A) /
        (A.card.factorial : ℝ)) =
      forresterScaledJackCoefficient N β s A.card := by
  rw [translate_one_normalizedJackPolynomial_rectangular]
  simpa only [inv_inv, padCircularJackSignature] using
    scaled_coeff_rectangularDualCauchyExpansion hβ N s A

end
end CircJacMoments
