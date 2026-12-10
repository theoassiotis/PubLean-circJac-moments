module

public import CircJacMoments.JackTranslationTaylor
public import CBetaE.FiniteDualCauchy
import CBetaE.JackPolynomialLeadingTerm
import Mathlib.Data.Finset.Max

/-! The rectangular translation coefficients are computed in the rank where
the rectangular Jack is a determinant power, then lifted to the circular
dual-Cauchy rank using stability of the lowering paths. -/

@[expose] public section

open CBetaE Finset MvPolynomial
open scoped BigOperators Classical

namespace CircJacMoments

noncomputable section

private def signaturePrefix {n : ℕ} (a : Signature n) (r : Fin (n + 1)) : ℕ :=
  ∑ j : Fin r.val, a.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ r.isLt)⟩

private theorem signaturePrefix_succ {n : ℕ} (a : Signature n) (i : Fin n) :
    signaturePrefix a i.succ = signaturePrefix a i.castSucc + a.val i := by
  change (∑ j : Fin (i.val + 1),
    a.val ⟨j.val, j.isLt.trans_le (Nat.succ_le_of_lt i.isLt)⟩) = _
  rw [Fin.sum_univ_castSucc]
  rfl

private def signaturePrefixScore {n : ℕ} (a : Signature n) : ℕ :=
  ∑ r : Fin (n + 1), signaturePrefix a r

private theorem signaturePrefixScore_lt {n : ℕ} {a b : Signature n}
    (hab : ∀ r, signaturePrefix a r ≤ signaturePrefix b r) (hne : a ≠ b) :
    signaturePrefixScore a < signaturePrefixScore b := by
  apply lt_of_le_of_ne (Finset.sum_le_sum fun r _ => hab r)
  intro he
  apply hne
  have h := (Finset.sum_eq_sum_iff_of_le
    (fun r (_ : r ∈ (univ : Finset (Fin (n + 1)))) => hab r)).mp he
  apply Subtype.ext
  funext i
  have h0 := h i.castSucc (mem_univ _)
  have h1 := h i.succ (mem_univ _)
  simp only [signaturePrefix_succ] at h1
  omega

private theorem signaturePrefix_le_of_coeff_ne_zero {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {a b : Signature n}
    (hne : (jackPolynomial θ hθ b).coeff (signatureExponent a) ≠ 0) (r : Fin (n + 1)) :
    signaturePrefix a r ≤ signaturePrefix b r := by
  by_contra! hbad
  apply hne
  rw [jackPolynomial, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [jackPolynomialTerm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
  split_ifs with hp
  · exfalso
    apply not_le_of_gt hbad
    have he (i : Fin n) : a.val i = p.toGTPattern.rowIncrement i := by
      have hi := congrArg (fun e : Fin n →₀ ℕ => e i) hp
      simpa only [signatureExponent_apply, Finsupp.indicator_of_mem (mem_univ _)] using hi
    simp only [signaturePrefix, he]
    exact rowIncrement_prefix_le p r.val (Nat.le_of_lt_succ r.isLt)
  · simp

/-- Finite expansions in distinct normalized Jack polynomials have unique
coefficients. Prefix dominance and the monic leading term suffice. -/
theorem normalizedJackPolynomial_sum_coefficients_unique {n : ℕ} {θ : ℝ}
    (hθ : 0 < θ) {ι : Type*} [Fintype ι] (f : ι → Signature n) (hf : Function.Injective f)
    {a b : ι → ℝ}
    (he : (∑ i, C (a i) * normalizedJackPolynomial θ hθ (f i)) =
      ∑ i, C (b i) * normalizedJackPolynomial θ hθ (f i)) :
    a = b := by
  let c (i : ι) := a i - b i
  have hzero : (∑ i, C (c i) * normalizedJackPolynomial θ hθ (f i)) = 0 := by
    simp only [c, map_sub, sub_mul, sum_sub_distrib, he, sub_self]
  funext i
  by_contra hne
  let S := (univ : Finset ι).filter (fun j => c j ≠ 0)
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, sub_ne_zero.mpr hne⟩⟩
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image (fun j => signaturePrefixScore (f j)) hs
  have hcj : c j ≠ 0 := (mem_filter.mp hj).2
  have h := congrArg (fun P : JackPolynomial n => P.coeff (signatureExponent (f j))) hzero
  simp only [normalizedJackPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    AddMonoidAlgebra.coeff_zero] at h
  rw [Finset.sum_eq_single j] at h
  · rw [coeff_jackPolynomial_signature θ hθ (f j), mul_one] at h
    exact (mul_ne_zero hcj (inv_ne_zero (jackPrincipalSignature_pos hθ (f j)).ne')) h
  · intro l _ hlj
    by_cases hcl : c l = 0
    · simp [hcl]
    · have hl : l ∈ S := mem_filter.mpr ⟨mem_univ _, hcl⟩
      have hcoeff : (jackPolynomial θ hθ (f l)).coeff (signatureExponent (f j)) = 0 := by
        by_contra hcoeff
        have hstrict := signaturePrefixScore_lt
          (signaturePrefix_le_of_coeff_ne_zero hθ hcoeff) (fun heq => hlj (hf heq).symm)
        exact (not_lt_of_ge (hmax l hl)) hstrict
      simp [hcoeff]
  · simp


private theorem translate_one_normalizedJackPolynomial_reindex {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) {ι : Type*} [Fintype ι] (f : ι → Signature n)
    (hf : Function.Injective f)
    (hrange : ∀ a : Signature n, (∀ i, a.val i ≤ top.val i) ↔ ∃ b, f b = a) :
    eval₂Hom C (fun i => 1 + X i) (normalizedJackPolynomial θ hθ top) =
      ∑ b, C (jackTranslationPathWeight θ (rowSum top.val - rowSum (f b).val) top (f b) /
        ((rowSum top.val - rowSum (f b).val).factorial : ℝ)) *
          normalizedJackPolynomial θ hθ (f b) := by
  let d := rowSum top.val
  let I := Σ k : ℕ, SignatureOfDegree n (d-k)
  let S : Finset I := (range (d+1)).sigma (fun _ => univ)
  let T := S.filter (fun a => ∀ i, a.2.val.val i ≤ top.val i)
  let F (a : I) := C (jackTranslationPathWeight θ a.1 top a.2.val / (a.1.factorial : ℝ)) *
    normalizedJackPolynomial θ hθ a.2.val
  have hbounded (b : ι) : ∀ i, (f b).val i ≤ top.val i := (hrange (f b)).mpr ⟨b, rfl⟩
  have hd (b : ι) : rowSum (f b).val ≤ d := Finset.sum_le_sum fun i _ => hbounded b i
  let g (b : ι) : I :=
    ⟨d-rowSum (f b).val, ⟨f b, by have := hd b; omega⟩⟩
  have hfilter : (∑ a ∈ T, F a) = ∑ a ∈ S, F a := by
    apply sum_filter_of_ne
    intro a _ hne
    by_contra! h
    obtain ⟨i, hi⟩ := h
    have hz := jackTranslationPathWeight_eq_zero_of_part_gt θ a.1 top a.2.val i hi
    simp [F, hz] at hne
  rw [translate_one_normalizedJackPolynomial hθ top, Finset.sum_sigma']
  change (∑ a ∈ S, F a) = ∑ b, F (g b)
  rw [← hfilter]
  symm
  refine Finset.sum_bij (fun b _ => g b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b _
    apply mem_filter.mpr
    refine ⟨mem_sigma.mpr ⟨mem_range.mpr (by dsimp [g]; omega), mem_univ _⟩, hbounded b⟩
  · intro b _ c _ he
    exact hf (congrArg (fun a : I => a.2.val) he)
  · intro a ha
    obtain ⟨b, hba⟩ := (hrange a.2.val).mp (mem_filter.mp ha).2
    have hk := mem_range.mp (mem_sigma.mp (mem_filter.mp ha).1).1
    rcases a with ⟨k, ⟨a, had⟩⟩
    change f b = a at hba
    subst a
    change k < d + 1 at hk
    have hke : d - rowSum (f b).val = k := by
      have h := had
      change rowSum (f b).val = d - k at h
      omega
    refine ⟨b, mem_univ _, ?_⟩
    change Sigma.mk (d - rowSum (f b).val) _ = Sigma.mk k _
    apply Sigma.ext hke
    cases hke
    rfl

/-- The diagram adapter agrees with the pinned source's diagram conversion. -/
theorem jackSignatureDiagram_eq_signatureDiagram {n : ℕ} (top : Signature n) :
    jackSignatureDiagram top = top.diagram := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, Signature.mem_diagram,
    YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < n
  · rw [show (jackSignatureDiagram top).rowLen i = top.val ⟨i, hi⟩ from
      jackSignatureDiagram_rowLen top ⟨i, hi⟩]
    exact ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩
  · rw [jackSignatureDiagram_rowLen_eq_zero _ (Nat.le_of_not_gt hi)]
    simp [hi]

/-- The source's finite conjugation is the transpose diagram at its declared rank. -/
theorem conjugateIn_eq_jackDiagramSignature_transpose {n m : ℕ} (top : Signature n)
    (h : ∀ i, top.val i ≤ m) :
    top.conjugateIn m h = jackDiagramSignature m (jackSignatureDiagram top).transpose := by
  apply Subtype.ext
  funext i
  change top.diagram.colLen i.val = (jackSignatureDiagram top).transpose.rowLen i.val
  rw [jackSignatureDiagram_eq_signatureDiagram, YoungDiagram.rowLen_transpose]

/-- A diagram fitting in the smaller rectangle, read at the circular rank. -/
def padCircularJackSignature {s N : ℕ} (a : BoundedSignature s N) : Signature (2 * s) :=
  jackDiagramSignature (2 * s) (jackSignatureDiagram a.val)

private theorem padCircularJackSignature_castLE {s N : ℕ} (a : BoundedSignature s N) (i : Fin s) :
    (padCircularJackSignature a).val (Fin.castLE (by omega : s ≤ 2*s) i) = a.val.val i :=
  jackSignatureDiagram_rowLen a.val i

private theorem padCircularJackSignature_injective (s N : ℕ) :
    Function.Injective (@padCircularJackSignature s N) := by
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have h := congrArg (fun z : Signature (2*s) => z.val (Fin.castLE (by omega : s ≤ 2*s) i)) he
  simpa only [padCircularJackSignature_castLE] using h

private theorem padCircularJackSignature_bound {s N : ℕ} (a : BoundedSignature s N)
    (i : Fin (2*s)) : (padCircularJackSignature a).val i ≤ (rectangularSignature N s).val i := by
  change (jackSignatureDiagram a.val).rowLen i.val ≤ (if i.val < s then N else 0)
  split_ifs with hi
  · rw [show (jackSignatureDiagram a.val).rowLen i.val = a.val.val ⟨i.val, hi⟩ from
      jackSignatureDiagram_rowLen a.val ⟨i.val, hi⟩]
    exact a.property ⟨i.val, hi⟩
  · rw [jackSignatureDiagram_rowLen_eq_zero _ (Nat.le_of_not_gt hi)]

private theorem padCircularJackSignature_range {s N : ℕ} (b : Signature (2*s)) :
    (∀ i, b.val i ≤ (rectangularSignature N s).val i) ↔
      ∃ a : BoundedSignature s N, padCircularJackSignature a = b := by
  constructor
  · intro hb
    let e : Fin s → Fin (2*s) := Fin.castLE (by omega)
    let a : BoundedSignature s N := ⟨⟨fun i => b.val (e i), fun i j hij => b.property hij⟩,
      fun i => (hb (e i)).trans_eq (by change (if i.val < s then N else 0) = N; simp [i.isLt])⟩
    refine ⟨a, Subtype.ext (funext fun i => ?_)⟩
    change (jackSignatureDiagram a.val).rowLen i.val = b.val i
    by_cases hi : i.val < s
    · rw [show (jackSignatureDiagram a.val).rowLen i.val = a.val.val ⟨i.val, hi⟩ from
        jackSignatureDiagram_rowLen a.val ⟨i.val, hi⟩]
      rfl
    · rw [jackSignatureDiagram_rowLen_eq_zero _ (Nat.le_of_not_gt hi)]
      exact (Nat.eq_zero_of_le_zero ((hb i).trans_eq (ite_eq_right hi))).symm
  · rintro ⟨a, rfl⟩
    exact padCircularJackSignature_bound a

@[simp] theorem rowSum_padCircularJackSignature {s N : ℕ} (a : BoundedSignature s N) :
    rowSum (padCircularJackSignature a).val = rowSum a.val.val := by
  rw [padCircularJackSignature, rowSum_jackDiagramSignature _
    ((jackSignatureDiagram_colLen_zero_le a.val).trans (by omega : s ≤ 2*s)),
    jackSignatureDiagram_card]

private theorem rectangularSignature_eq_pad (N s : ℕ) :
    rectangularSignature N s = jackDiagramSignature (2*s) (jackSignatureDiagram (constantSignature s N)) := by
  apply Subtype.ext
  funext i
  change (if i.val < s then N else 0) = (jackSignatureDiagram (constantSignature s N)).rowLen i.val
  split_ifs with hi
  · exact (jackSignatureDiagram_rowLen (constantSignature s N) ⟨i.val, hi⟩).symm
  · exact (jackSignatureDiagram_rowLen_eq_zero _ (Nat.le_of_not_gt hi)).symm


theorem normalizedJackPolynomial_constantSignature {θ : ℝ} (hθ : 0 < θ) (s N : ℕ) :
    normalizedJackPolynomial θ hθ (constantSignature s N) =
      (∏ i : Fin s, (X i : JackPolynomial s)) ^ N := by
  have hA : jackPrincipalSignature θ (constantSignature s N) = 1 := by
    rw [← eval_ones_jackPolynomial_eq_principal hθ, jackPolynomial_constantSignature hθ]
    simp
  simp [normalizedJackPolynomial, hA, jackPolynomial_constantSignature hθ]

private theorem translate_one_normalizedJackPolynomial_constantSignature_dualCauchy
    {θ : ℝ} (hθ : 0 < θ) (s N : ℕ) :
    eval₂Hom C (fun i => 1 + X i) (normalizedJackPolynomial θ hθ (constantSignature s N)) =
      ∑ a : BoundedSignature s N,
        C (jackPrincipalSignature θ a.val *
          jackPrincipalSignature θ⁻¹ (a.val.conjugateIn N a.property)) *
            normalizedJackPolynomial θ hθ a.val := by
  have hDual := finite_dual_Cauchy_eval₂ (C : ℝ →+* JackPolynomial s) hθ
    (X : Fin s → JackPolynomial s) (fun _ : Fin N => (1 : JackPolynomial s))
  simp only [mul_one, prod_const, card_univ, Fintype.card_fin] at hDual
  have hleft :
      eval₂Hom C (fun i => 1 + X i) (normalizedJackPolynomial θ hθ (constantSignature s N)) =
        ∏ i : Fin s, (1 + (X i : JackPolynomial s)) ^ N := by
    rw [normalizedJackPolynomial_constantSignature hθ, map_pow, map_prod, Finset.prod_pow]
    simp only [eval₂Hom_X']
  rw [hleft, ← hDual, dualCauchySum]
  refine sum_congr rfl fun a _ => ?_
  have hEval (p : JackPolynomial N) :
      MvPolynomial.eval₂ C (fun _ => (1 : JackPolynomial s)) p = C (eval (fun _ => 1) p) := by
    have he : eval₂Hom C (fun _ : Fin N => (1 : JackPolynomial s)) =
        (C : ℝ →+* JackPolynomial s).comp (eval (fun _ => 1)) := by
      apply ringHom_ext <;> simp
    exact DFunLike.congr_fun he p
  rw [MvPolynomial.eval₂_eta, hEval, eval_ones_jackPolynomial_eq_principal]
  unfold normalizedJackPolynomial
  have hA := (jackPrincipalSignature_pos hθ a.val).ne'
  rw [← mul_assoc, ← map_mul,
    show jackPrincipalSignature θ a.val *
        jackPrincipalSignature θ⁻¹ (a.val.conjugateIn N a.property) *
        (jackPrincipalSignature θ a.val)⁻¹ =
      jackPrincipalSignature θ⁻¹ (a.val.conjugateIn N a.property) by field_simp]
  exact mul_comm _ _

/-- The dual Cauchy specialization computes every normalized translation
coefficient for a rectangular shape in the rank of the rectangle. -/
theorem jackTranslationPathWeight_constantSignature_div_factorial {θ : ℝ} (hθ : 0 < θ)
    {s N : ℕ} (a : BoundedSignature s N) :
    jackTranslationPathWeight θ
        (rowSum (constantSignature s N).val - rowSum a.val.val) (constantSignature s N) a.val /
      ((rowSum (constantSignature s N).val - rowSum a.val.val).factorial : ℝ) =
      jackPrincipalSignature θ a.val *
        jackPrincipalSignature θ⁻¹ (a.val.conjugateIn N a.property) := by
  have hTaylor := translate_one_normalizedJackPolynomial_reindex hθ (constantSignature s N)
    (fun b : BoundedSignature s N => b.val) Subtype.val_injective
    (fun b => ⟨fun h => ⟨⟨b,h⟩, rfl⟩, fun ⟨a,ha⟩ => ha ▸ a.property⟩)
  have hDual := translate_one_normalizedJackPolynomial_constantSignature_dualCauchy hθ s N
  exact congrFun (normalizedJackPolynomial_sum_coefficients_unique hθ
    (ι := BoundedSignature s N) (fun b => b.val) Subtype.val_injective
    (hTaylor.symm.trans hDual)) a

theorem jackTranslationPathWeight_rectangular_pad {θ : ℝ} (hθ : 0 < θ) {s N : ℕ}
    (k : ℕ) (a : BoundedSignature s N) :
    jackTranslationPathWeight θ k (rectangularSignature N s) (padCircularJackSignature a) =
      jackTranslationPathWeight θ k (constantSignature s N) a.val := by
  rw [rectangularSignature_eq_pad, padCircularJackSignature,
    jackTranslationPathWeight_jackDiagramSignature_eq_of_le hθ (by omega : s ≤ 2*s) k _ _
      (jackSignatureDiagram_colLen_zero_le _) (jackSignatureDiagram_colLen_zero_le _),
    jackDiagramSignature_jackSignatureDiagram, jackDiagramSignature_jackSignatureDiagram]

/-- The common-one shift of the circular rectangular Jack expands over
diagrams in the original rectangle, with the two principal specializations
from dual Cauchy in rank `s` and rank `N`. -/
theorem translate_one_normalizedJackPolynomial_rectangular {θ : ℝ} (hθ : 0 < θ) (N s : ℕ) :
    eval₂Hom C (fun i => 1 + X i) (normalizedJackPolynomial θ hθ (rectangularSignature N s)) =
      ∑ a : BoundedSignature s N,
        C (jackPrincipalSignature θ a.val *
          jackPrincipalSignature θ⁻¹ (a.val.conjugateIn N a.property)) *
            normalizedJackPolynomial θ hθ (padCircularJackSignature a) := by
  rw [translate_one_normalizedJackPolynomial_reindex hθ (rectangularSignature N s)
    padCircularJackSignature (padCircularJackSignature_injective s N) padCircularJackSignature_range]
  refine sum_congr rfl fun a _ => ?_
  have hdeg : rowSum (rectangularSignature N s).val = rowSum (constantSignature s N).val := by
    rw [rowSum_rectangularSignature]
    simp [rowSum, constantSignature, Nat.mul_comm]
  rw [hdeg, rowSum_padCircularJackSignature, jackTranslationPathWeight_rectangular_pad hθ,
    jackTranslationPathWeight_constantSignature_div_factorial hθ]

end
end CircJacMoments
