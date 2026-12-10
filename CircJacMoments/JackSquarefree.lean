module

public import CircJacMoments.JackDualHookRatio
public import CBetaE.ConjugateStripPaths
public import CBetaE.JackZeroStability
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finset.Preimage

/-! Squarefree Jack coefficients from one-box branching and the dual-hook recurrence. -/

@[expose] public section

open Finset MvPolynomial CBetaE
open scoped BigOperators Classical

namespace CircJacMoments

noncomputable section

/-- The exponent with coefficient one on the selected indices and zero elsewhere. -/
def jackSquarefreeExponent {ι : Type*} [DecidableEq ι] (A : Finset ι) : ι →₀ ℕ :=
  ∑ j ∈ A, Finsupp.single j 1

@[simp] theorem jackSquarefreeExponent_apply {ι : Type*} [DecidableEq ι] (A : Finset ι) (i : ι) :
    jackSquarefreeExponent A i = if i ∈ A then 1 else 0 := by
  unfold jackSquarefreeExponent
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private def squarefreePrefix {n : ℕ} (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
  A.preimage Fin.castSucc Fin.castSuccEmb.injective.injOn

private theorem mem_squarefreePrefix {n : ℕ} (A : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ squarefreePrefix A ↔ i.castSucc ∈ A :=
  mem_preimage

private theorem squarefreePrefix_card {n : ℕ} (A : Finset (Fin (n + 1))) :
    (squarefreePrefix A).card = A.card - (if Fin.last n ∈ A then 1 else 0) := by
  have h : (squarefreePrefix A).map Fin.castSuccEmb = A.erase (Fin.last n) := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [mem_squarefreePrefix, Fin.castSucc_ne_last]
  rw [← card_map Fin.castSuccEmb, h, card_erase_eq_ite]
  split_ifs <;> omega

private theorem last_notMem_range_castSucc (n : ℕ) : Fin.last n ∉ Set.range (@Fin.castSucc n) := by
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

private theorem coeff_rename_mul_last_power {n : ℕ} (A : Finset (Fin (n + 1)))
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) :
    (rename Fin.castSucc p * X (Fin.last n) ^ d).coeff (jackSquarefreeExponent A) =
      if d = (if Fin.last n ∈ A then 1 else 0) then
        p.coeff (jackSquarefreeExponent (squarefreePrefix A)) else 0 := by
  let e := jackSquarefreeExponent A
  let m := jackSquarefreeExponent (squarefreePrefix A)
  have heL : e (Fin.last n) = (if Fin.last n ∈ A then 1 else 0) := jackSquarefreeExponent_apply A _
  have hsplit : e = m.embDomain Fin.castSuccEmb + Finsupp.single (Fin.last n) (e (Fin.last n)) := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      rw [Finsupp.embDomain_of_notMem_range Fin.castSuccEmb _ _ (last_notMem_range_castSucc n), zero_add]
    · change e i.castSucc =
        (m.embDomain Fin.castSuccEmb + Finsupp.single (Fin.last n) (e (Fin.last n))) (Fin.castSuccEmb i)
      rw [Finsupp.add_apply, Finsupp.embDomain_apply_self]
      have hne : Fin.last n ≠ Fin.castSuccEmb i := Ne.symm (Fin.castSucc_ne_last i)
      rw [Finsupp.single_eq_of_ne (Ne.symm hne), add_zero]
      simp only [e, m, jackSquarefreeExponent_apply, mem_squarefreePrefix]
  change (_ : MvPolynomial (Fin (n + 1)) ℝ).coeff e = _
  rw [← heL]
  by_cases hd : d = e (Fin.last n)
  · rw [ite_eq_left hd, hd]
    conv_lhs => arg 2; rw [hsplit]
    rw [X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact coeff_rename_embDomain Fin.castSuccEmb p m
  · rw [ite_eq_right hd, X_pow_eq_monomial, coeff_mul_monomial']
    simp only [Finsupp.single_le_iff]
    split_ifs with h
    · rw [mul_one]
      apply coeff_rename_eq_zero
      intro u hu
      have hlast := DFunLike.congr_fun hu (Fin.last n)
      rw [Finsupp.mapDomain_of_notMem_range u (Fin.last n) (last_notMem_range_castSucc n),
        Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hlast
      omega
    · rfl

private theorem canRaiseSet_singleton_iff {q : ℕ} (top : Signature q) (i : Fin q) :
    top.CanRaiseSet {i} ↔ top.CanRaise i := by
  constructor
  · intro h j hj
    have hh := h hj.le
    simp [Finset.mem_singleton, hj.ne] at hh
    omega
  · intro h j k hjk
    have hh := (top.raise i h).property hjk
    simpa only [Signature.raise_val, Finset.mem_singleton] using hh

private theorem raiseSet_singleton_eq_raise {q : ℕ} (top : Signature q) (i : Fin q)
    (h : top.CanRaiseSet {i}) :
    top.raiseSet {i} h = top.raise i ((canRaiseSet_singleton_iff top i).mp h) := by
  apply Subtype.ext
  funext j
  simp only [Signature.raiseSet_val, Signature.raise_val, Finset.mem_singleton]

private theorem lower_width {n q : ℕ} {top : Signature (n + 1)}
    (hwidth : ∀ j, top.val j ≤ q) (μ : LowerSignature top) (j : Fin n) :
    μ.val.val j ≤ q :=
  (μ.property j).2.trans (hwidth j.castSucc)

private theorem conjugate_lower_le_rank {n q : ℕ} {top : Signature (n + 1)}
    (hwidth : ∀ j, top.val j ≤ q) (μ : LowerSignature top) (j : Fin q) :
    (μ.val.conjugateIn q (lower_width hwidth μ)).val j ≤ n :=
  μ.val.conjugateIn_le q (lower_width hwidth μ) j

/-- The conjugate of a branch of degree one removes a single box. -/
private theorem lower_branch_conjugates_to_removal {n q : ℕ} (top : Signature (n + 1))
    (hwidth : ∀ j, top.val j ≤ q) (μ : LowerSignature top)
    (hμ : rowSum top.val - rowSum μ.val.val = 1) :
    ∃ k : (top.conjugateIn q hwidth).LowerIndex,
      (top.conjugateIn q hwidth).lower k.val k.property =
        μ.val.conjugateIn q (lower_width hwidth μ) := by
  let a := μ.val.conjugateIn q (lower_width hwidth μ)
  let b := top.conjugateIn q hwidth
  have ha : ∀ j : Fin q, a.val j ≤ n := conjugate_lower_le_rank hwidth μ
  have hb : ∀ j : Fin q, b.val j ≤ n + 1 := top.conjugateIn_le q hwidth
  have hca : a.conjugateIn n ha = μ.val :=
    μ.val.conjugateIn_conjugateIn q (lower_width hwidth μ)
  have hcb : b.conjugateIn (n + 1) hb = top :=
    top.conjugateIn_conjugateIn q hwidth
  have hI : Interlaces (a.conjugateIn n ha).val (b.conjugateIn (n + 1) hb).val := by
    rw [hca, hcb]
    exact μ.property
  let t := a.stripOfRowBounds b (a.row_bounds_of_conjugate_interlaces b ha hb hI)
  have ht : t.raised = b := Signature.raised_stripOfRowBounds a b _
  have hd : rowSum b.val - rowSum a.val = 1 := by
    simpa only [a, b, Signature.rowSum_conjugateIn] using hμ
  have hc : t.val.card = 1 := by
    rw [← ht, Signature.AllStrips.raised, Signature.rowSum_raiseSet, Nat.add_sub_cancel_left] at hd
    exact hd
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have hs : a.CanRaiseSet {i} := hi ▸ t.property
  have hr : a.raise i ((canRaiseSet_singleton_iff a i).mp hs) = b := by
    rw [← raiseSet_singleton_eq_raise a i hs, ← ht]
    unfold Signature.AllStrips.raised
    congr
    exact hi.symm
  have hcan : b.CanLower i := hr ▸ a.canLower_raise i ((canRaiseSet_singleton_iff a i).mp hs)
  refine ⟨⟨i, hcan⟩, ?_⟩
  change b.lower i hcan = a
  apply Subtype.ext
  funext j
  have hvals := congrFun (congrArg Subtype.val hr) j
  rw [Signature.raise_val] at hvals
  rw [Signature.lower_val, ← hvals, Nat.add_sub_cancel]

private theorem legal_removal_has_conjugate_width {n q : ℕ} (top : Signature (n + 1))
    (hwidth : ∀ j, top.val j ≤ q) (hdeg : rowSum top.val ≤ n + 1)
    (k : (top.conjugateIn q hwidth).LowerIndex) :
      ∀ j, ((top.conjugateIn q hwidth).lower k.val k.property).val j ≤ n := by
  intro j
  have hsum := (top.conjugateIn q hwidth).rowSum_lower_add_one k.val k.property
  rw [Signature.rowSum_conjugateIn] at hsum
  have hpart := Finset.single_le_sum
    (f := ((top.conjugateIn q hwidth).lower k.val k.property).val) (fun _ _ => Nat.zero_le _) (mem_univ j)
  change ((top.conjugateIn q hwidth).lower k.val k.property).val j ≤
    rowSum ((top.conjugateIn q hwidth).lower k.val k.property).val at hpart
  omega

private def branchFromRemoval {n q : ℕ} (top : Signature (n + 1))
    (hwidth : ∀ j, top.val j ≤ q) (hdeg : rowSum top.val ≤ n + 1)
    (k : (top.conjugateIn q hwidth).LowerIndex) : LowerSignature top :=
  let b := top.conjugateIn q hwidth
  let a := b.lower k.val k.property
  let ha := legal_removal_has_conjugate_width top hwidth hdeg k
  ⟨a.conjugateIn n ha, by
    have hcan := b.canRaise_lower k.val k.property
    have hs := (canRaiseSet_singleton_iff a k.val).mpr hcan
    have hs' := a.interlaces_conjugate_raiseSet {k.val} hs ha
    have hr : a.raiseSet {k.val} hs = b := by
      rw [raiseSet_singleton_eq_raise, Signature.raise_lower]
    simp only [hr] at hs'
    rw [top.conjugateIn_conjugateIn q hwidth] at hs'
    exact hs'⟩

private theorem branchFromRemoval_conjugate {n q : ℕ} (top : Signature (n + 1))
    (hwidth : ∀ j, top.val j ≤ q) (hdeg : rowSum top.val ≤ n + 1)
    (k : (top.conjugateIn q hwidth).LowerIndex) :
    (branchFromRemoval top hwidth hdeg k).val.conjugateIn q
        (lower_width hwidth (branchFromRemoval top hwidth hdeg k)) =
      (top.conjugateIn q hwidth).lower k.val k.property := by
  exact _root_.CBetaE.Signature.conjugateIn_conjugateIn _
    n (legal_removal_has_conjugate_width top hwidth hdeg k)

private theorem branchFromRemoval_degree {n q : ℕ} (top : Signature (n + 1))
    (hwidth : ∀ j, top.val j ≤ q) (hdeg : rowSum top.val ≤ n + 1)
    (k : (top.conjugateIn q hwidth).LowerIndex) :
    rowSum top.val - rowSum (branchFromRemoval top hwidth hdeg k).val.val = 1 := by
  have h := (top.conjugateIn q hwidth).rowSum_lower_add_one k.val k.property
  rw [← branchFromRemoval_conjugate top hwidth hdeg k, Signature.rowSum_conjugateIn,
    Signature.rowSum_conjugateIn] at h
  omega

private theorem branchFromRemoval_weight {n q : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature (n + 1)) (hwidth : ∀ j, top.val j ≤ q) (hdeg : rowSum top.val ≤ n + 1)
    (k : (top.conjugateIn q hwidth).LowerIndex) :
    branchingProduct θ (branchFromRemoval top hwidth hdeg k).val.val top.val =
      oneBoxHookProduct θ⁻¹ ((top.conjugateIn q hwidth).lower k.val k.property) k.val := by
  let b := top.conjugateIn q hwidth
  let a := b.lower k.val k.property
  let ha := legal_removal_has_conjugate_width top hwidth hdeg k
  have hcan := b.canRaise_lower k.val k.property
  have hs := (canRaiseSet_singleton_iff a k.val).mpr hcan
  have hr : a.raiseSet {k.val} hs = b := by
    rw [raiseSet_singleton_eq_raise, Signature.raise_lower]
  have h := stripHookProduct_eq_branchingProduct_conjugate (inv_pos.mpr hθ) a {k.val} hs ha
  have hconj : (a.raiseSet {k.val} hs).conjugateIn (n + 1) (a.raiseSet_width {k.val} hs ha) = top := by
    apply Signature.diagram_injective (n + 1)
    rw [Signature.diagram_conjugateIn, hr]
    change (top.conjugateIn q hwidth).diagram.transpose = _
    rw [Signature.diagram_conjugateIn, YoungDiagram.transpose_transpose]
  rw [hconj, inv_inv, stripHookProduct_singleton] at h
  exact h.symm

private theorem sum_degree_one_branches {n q : ℕ} (top : Signature (n + 1))
    (hwidth : ∀ j, top.val j ≤ q) (hdeg : rowSum top.val ≤ n + 1)
    (f : LowerSignature top → ℝ) :
    (∑ μ ∈ univ.filter (fun μ : LowerSignature top =>
      rowSum top.val - rowSum μ.val.val = 1), f μ) =
      ∑ k : (top.conjugateIn q hwidth).LowerIndex, f (branchFromRemoval top hwidth hdeg k) := by
  symm
  apply Finset.sum_bij (fun k _ => branchFromRemoval top hwidth hdeg k)
  · intro k _
    exact mem_filter.mpr ⟨mem_univ _, branchFromRemoval_degree top hwidth hdeg k⟩
  · intro k _ j _ hj
    apply Subtype.ext
    have hh := congrArg (fun μ : LowerSignature top => μ.val.conjugateIn q (lower_width hwidth μ)) hj
    rw [branchFromRemoval_conjugate, branchFromRemoval_conjugate] at hh
    have hv := congrFun (congrArg Subtype.val hh) k.val
    by_contra hne
    rw [Signature.lower_val, Signature.lower_val, ite_eq_left rfl, ite_eq_right hne, Nat.sub_zero] at hv
    have := k.property.1
    omega
  · intro μ hμ
    obtain ⟨k, hk⟩ := lower_branch_conjugates_to_removal top hwidth μ (mem_filter.mp hμ).2
    refine ⟨k, mem_univ _, ?_⟩
    apply Subtype.ext
    apply Signature.conjugateIn_inj _ _ (lower_width hwidth _) (lower_width hwidth μ)
    rw [branchFromRemoval_conjugate, hk]
  · intro _ _
    rfl

/-- The product of lower hooks in the monic Jack parameter `1/θ`. -/
def jackMonicHook {n : ℕ} (θ : ℝ) (top : Signature n) : ℝ :=
  ∏ b ∈ top.diagram.cells, ((1 / θ) * (arm top.diagram b : ℝ) + leg top.diagram b + 1)

theorem spectralDualHook_conjugateIn_eq_monicHook {n q : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (hwidth : ∀ j, top.val j ≤ q) :
    spectralDualHook θ⁻¹ (top.conjugateIn q hwidth) = jackMonicHook θ top := by
  let a := top.conjugateIn q hwidth
  have ha : jackDiagramSignature q a.diagram = a := by
    apply Subtype.ext
    funext i
    exact a.diagram_rowLen i
  change spectralDualHook θ⁻¹ a = _
  rw [← ha, spectralDualHook_jackDiagramSignature a.diagram (a.colLen_le_rank 0) (inv_pos.mpr hθ)]
  have hD : a.diagram = top.diagram.transpose := top.diagram_conjugateIn q hwidth
  rw [hD, jackMonicHook]
  apply Finset.prod_bij (fun b _ => b.swap)
  · rintro ⟨i, j⟩ hb
    simpa only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk] using hb
  · intro b _ c _ h
    exact Prod.swap_injective h
  · intro b hb
    refine ⟨b.swap, ?_, Prod.swap_swap b⟩
    simpa only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap] using hb
  · rintro ⟨i, j⟩ _
    unfold arm leg
    simp only [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose, Prod.swap_prod_mk]
    rw [one_div]
    ring

/-- The coefficient of any squarefree monomial of the Jack degree is
the degree factorial divided by the monic lower-hook product. -/
theorem jackPolynomial_coeff_squarefree {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (A : Finset (Fin n)) (hA : A.card = rowSum top.val) :
    (jackPolynomial θ hθ top).coeff (jackSquarefreeExponent A) =
      (A.card.factorial : ℝ) / jackMonicHook θ top := by
  induction n with
  | zero =>
    have htop : top = constantSignature 0 0 := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    subst top
    have he : A = ∅ := by ext i; exact Fin.elim0 i
    have hd : (constantSignature 0 0).diagram.cells = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro b hb
      have := (constantSignature 0 0).diagram_height b ((YoungDiagram.mem_cells _).mp hb)
      omega
    simp [he, jackMonicHook, hd, jackSquarefreeExponent, jackPolynomial_constantSignature]
  | succ n ih =>
    let B := squarefreePrefix A
    have hB := squarefreePrefix_card A
    change B.card = _ at hB
    have hdeg : rowSum top.val ≤ n + 1 := by
      rw [← hA]
      simpa using card_le_univ A
    have hwidth (j : Fin (n + 1)) : top.val j ≤ n + 1 := by
      have hp : top.val j ≤ rowSum top.val :=
        single_le_sum (f := top.val) (fun _ _ => Nat.zero_le _) (mem_univ j)
      exact hp.trans hdeg
    rw [jackPolynomial_branching, coeff_sum]
    simp_rw [mul_assoc, coeff_C_mul, coeff_rename_mul_last_power, mul_ite, mul_zero, ← sum_filter]
    by_cases hl : Fin.last n ∈ A
    · rw [ite_eq_left hl] at hB ⊢
      rw [sum_degree_one_branches top hwidth hdeg]
      let c := top.conjugateIn (n + 1) hwidth
      let μ (k : c.LowerIndex) := branchFromRemoval top hwidth hdeg k
      change (∑ k : c.LowerIndex, branchingProduct θ (μ k).val.val top.val *
        (jackPolynomial θ hθ (μ k).val).coeff (jackSquarefreeExponent B)) = _
      have hh (k : c.LowerIndex) : B.card = rowSum (μ k).val.val := by
        have hd := branchFromRemoval_degree top hwidth hdeg k
        change rowSum top.val - rowSum (μ k).val.val = 1 at hd
        have hl := (μ k).rowSum_le_top
        omega
      have hhook (k : c.LowerIndex) :
          jackMonicHook θ (μ k).val = spectralDualHook θ⁻¹ (c.lower k.val k.property) := by
        rw [← spectralDualHook_conjugateIn_eq_monicHook hθ (μ k).val (lower_width hwidth (μ k)),
          branchFromRemoval_conjugate]
      have hcoeff (k : c.LowerIndex) :=
        ih (μ k).val B (hh k)
      simp_rw [hcoeff, hhook]
      simp_rw [show ∀ k : c.LowerIndex, branchingProduct θ (μ k).val.val top.val =
        oneBoxHookProduct θ⁻¹ (c.lower k.val k.property) k.val from
        branchFromRemoval_weight hθ top hwidth hdeg]
      have ht : (∑ k : c.LowerIndex,
        oneBoxHookProduct θ⁻¹ (c.lower k.val k.property) k.val *
          ((B.card.factorial : ℝ) / spectralDualHook θ⁻¹ (c.lower k.val k.property))) =
          (B.card.factorial : ℝ) * (rowSum c.val : ℝ) / spectralDualHook θ⁻¹ c := by
        rw [mul_div_assoc, ← sum_spectralDualHook_inverse_mul_oneBoxHook (inv_pos.mpr hθ), mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [ht, spectralDualHook_conjugateIn_eq_monicHook hθ top hwidth, Signature.rowSum_conjugateIn]
      rw [← hA, show A.card = B.card + 1 by have := Finset.card_pos.mpr ⟨_, hl⟩; omega,
        Nat.factorial_succ, Nat.cast_mul, mul_comm]
    · rw [ite_eq_right hl, Nat.sub_zero] at hB
      rw [ite_eq_right hl]
      have hn : rowSum top.val ≤ n := by
        have hc := card_le_univ B
        simp only [Fintype.card_fin, hB, hA] at hc
        exact hc
      have hlast : top.val (Fin.last n) = 0 := by
        by_contra! hne
        have hpos : 1 ≤ top.val (Fin.last n) := Nat.one_le_iff_ne_zero.mpr hne
        have hle (i : Fin (n + 1)) : 1 ≤ top.val i := hpos.trans (top.property (Fin.le_last i))
        have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin (n + 1)))) (fun i _ => hle i)
        change (∑ _ : Fin (n + 1), (1 : ℕ)) ≤ rowSum top.val at hsum
        simp at hsum
        omega
      have hrow : rowSum top.dropLast.val = rowSum top.val := by
        conv_rhs => unfold rowSum; rw [Fin.sum_univ_castSucc, hlast, add_zero]
        rfl
      let a : LowerSignature top :=
        ⟨top.dropLast, fun i => ⟨top.property (Fin.castSucc_le_succ i), le_rfl⟩⟩
      have had : rowSum top.val - rowSum a.val.val = 0 := by simp [a, hrow]
      have ha (μ : LowerSignature top) (hμ : rowSum top.val - rowSum μ.val.val = 0) : μ = a := by
        apply Subtype.ext
        apply Subtype.ext
        funext j
        have hbound : ∀ i ∈ (univ : Finset (Fin n)), μ.val.val i ≤ top.dropLast.val i :=
          fun i _ => (μ.property i).2
        have hsum : rowSum μ.val.val = rowSum top.dropLast.val := by
          have := μ.rowSum_le_top
          omega
        exact (Finset.sum_eq_sum_iff_of_le hbound).mp hsum j (mem_univ j)
      rw [Finset.sum_eq_single_of_mem a (mem_filter.mpr ⟨mem_univ _, had⟩)]
      · change branchingProduct θ top.dropLast.val top.val *
          (jackPolynomial θ hθ top.dropLast).coeff (jackSquarefreeExponent B) = _
        have hdp : top.dropLast.snocZero = top := by
          apply Subtype.ext
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp [hlast]
          · rw [Signature.snocZero_castSucc]
            rfl
        rw [branchingProduct_dropLast top hθ, one_mul, ih top.dropLast B (by omega), hB]
        have he : top.dropLast.diagram = top.diagram := by
          rw [← Signature.diagram_snocZero, hdp]
        simp [jackMonicHook, he]
      · intro μ hμ hne
        exact (hne (ha μ (mem_filter.mp hμ).2)).elim

end
end CircJacMoments
