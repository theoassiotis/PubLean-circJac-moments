module

public import CircJacMoments.JackNormalizedLowering
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative

/-! Taylor coefficients of common translation, and the stable coefficients
obtained by iterating the one-box Jack lowering rule. -/

@[expose] public section

open CBetaE Finset MvPolynomial
open scoped BigOperators Classical Polynomial

namespace CircJacMoments

noncomputable section

/-- The one-variable polynomial obtained by adding one common indeterminate to
every coordinate of a multivariable polynomial. -/
def jackTranslatePolynomial {n : ℕ} (p : JackPolynomial n) (x : Fin n → ℝ) : ℝ[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.X) p

theorem eval_jackTranslatePolynomial {n : ℕ} (p : JackPolynomial n) (x : Fin n → ℝ)
    (y : ℝ) :
    (jackTranslatePolynomial p x).eval y = eval (fun i => x i + y) p := by
  have h : (Polynomial.evalRingHom y).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin n => Polynomial.C (x i) + Polynomial.X)) =
      eval (fun i => x i + y) := by
    apply ringHom_ext <;> simp
  exact DFunLike.congr_fun h p

private theorem jackE0_mul_X {n : ℕ} (p : JackPolynomial n) (j : Fin n) :
    jackE0 (p * X j) = jackE0 p * X j + p := by
  classical
  simp only [jackE0, pderiv_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have h : (∑ i : Fin n, pderiv i (X j : JackPolynomial n)) = 1 := by
    rw [Fintype.sum_eq_single j]
    · exact pderiv_X_self _
    · intro i hi
      exact pderiv_X_of_ne hi.symm
  rw [h, mul_one]

theorem derivative_jackTranslatePolynomial {n : ℕ} (p : JackPolynomial n)
    (x : Fin n → ℝ) :
    (jackTranslatePolynomial p x).derivative = jackTranslatePolynomial (jackE0 p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [jackTranslatePolynomial, jackE0]
  | add p q hp hq =>
    simp only [jackTranslatePolynomial, eval₂_add, jackE0, map_add,
      Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    rw [jackE0_mul_X]
    simp only [jackTranslatePolynomial] at hp
    simp only [jackTranslatePolynomial, eval₂_mul, eval₂_X, eval₂_add, Polynomial.derivative_mul,
      hp, map_add, Polynomial.derivative_C, Polynomial.derivative_X, zero_add, mul_one]

theorem iterate_derivative_jackTranslatePolynomial {n : ℕ} (p : JackPolynomial n)
    (x : Fin n → ℝ) (k : ℕ) :
    (Polynomial.derivative^[k]) (jackTranslatePolynomial p x) =
      jackTranslatePolynomial ((jackE0^[k]) p) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_jackTranslatePolynomial,
      Function.iterate_succ_apply']

/-- The (k)th common-translation coefficient is the (k)th all-ones
directional differential divided by (k!). -/
theorem coeff_jackTranslatePolynomial {n : ℕ} (p : JackPolynomial n)
    (x : Fin n → ℝ) (k : ℕ) :
    (jackTranslatePolynomial p x).coeff k = eval x ((jackE0^[k]) p) / (k.factorial : ℝ) := by
  have h := congrArg (fun q : ℝ[X] => q.coeff 0)
    (iterate_derivative_jackTranslatePolynomial p x k)
  rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul,
    Polynomial.coeff_zero_eq_eval_zero,
    eval_jackTranslatePolynomial] at h
  simp only [add_zero] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).2 (by
    rwa [mul_comm])

/-- The weight of all paths with exactly (k) box removals, beginning at
`top` and ending at `bottom`. -/
def jackTranslationPathWeight {n : ℕ} (θ : ℝ) (k : ℕ)
    (top bottom : Signature n) : ℝ := by
  classical
  exact Nat.rec (fun a => if a = bottom then 1 else 0)
    (fun _ previous a => ∑ i : a.LowerIndex, jackSpectralLoweringWeight θ a i.val *
      previous (a.lower i.val i.property)) k top

theorem jackTranslationPathWeight_zero {n : ℕ} (θ : ℝ) (top bottom : Signature n) :
    jackTranslationPathWeight θ 0 top bottom = if top = bottom then 1 else 0 := by
  classical
  rfl

theorem jackTranslationPathWeight_succ {n : ℕ} (θ : ℝ) (k : ℕ) (top bottom : Signature n) :
    jackTranslationPathWeight θ (k + 1) top bottom =
      ∑ i : top.LowerIndex, jackSpectralLoweringWeight θ top i.val *
        jackTranslationPathWeight θ k (top.lower i.val i.property) bottom := rfl

                                                                      
                                                                    
                                        
theorem jackTranslationPathWeight_snocZero {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (k : ℕ)
    (top bottom : Signature n) :
    jackTranslationPathWeight θ k top.snocZero bottom.snocZero =
      jackTranslationPathWeight θ k top bottom := by
  classical
  induction k generalizing top with
  | zero =>
    have hpad : top.snocZero = bottom.snocZero ↔ top = bottom := by
      constructor
      · intro h
        simpa only [Signature.dropLast_snocZero] using congrArg (@Signature.dropLast n) h
      · exact congrArg Signature.snocZero
    simp only [jackTranslationPathWeight_zero, hpad]
  | succ k ih =>
    rw [jackTranslationPathWeight_succ, jackTranslationPathWeight_succ]
    symm
    refine Fintype.sum_equiv top.lowerIndexSnocZeroEquiv _ _ fun i => ?_
    change jackSpectralLoweringWeight θ top i.val *
        jackTranslationPathWeight θ k (top.lower i.val i.property) bottom =
      jackSpectralLoweringWeight θ top.snocZero i.val.castSucc *
        jackTranslationPathWeight θ k
          (top.snocZero.lower i.val.castSucc
            ((top.canLower_snocZero_castSucc_iff i.val).2 i.property)) bottom.snocZero
    rw [jackSpectralLoweringWeight_snocZero_castSucc hθ, Signature.lower_snocZero, ih]

/-- An endpoint outside the starting diagram has zero path weight. -/
theorem jackTranslationPathWeight_eq_zero_of_part_gt {n : ℕ} (θ : ℝ) (k : ℕ)
    (top bottom : Signature n) (i : Fin n) (hi : top.val i < bottom.val i) :
    jackTranslationPathWeight θ k top bottom = 0 := by
  induction k generalizing top with
  | zero =>
    have hne : top ≠ bottom := fun h => (lt_irrefl _ (h ▸ hi))
    rw [jackTranslationPathWeight_zero, ite_eq_right hne]
  | succ k ih =>
    rw [jackTranslationPathWeight_succ]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := ih (top.lower j.val j.property)
      ((Nat.sub_le _ _).trans_lt hi)
    rw [h, mul_zero]

/-- Reading the same Young diagram at rank one larger appends exactly one
zero when the diagram already fits in the smaller rank. -/
theorem jackDiagramSignature_snocZero {n : ℕ} (κ : YoungDiagram) (hκ : κ.colLen 0 ≤ n) :
    (jackDiagramSignature n κ).snocZero = jackDiagramSignature (n + 1) κ := by
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Signature.snocZero_last]
    change 0 = κ.rowLen n
    rw [← jackSignatureDiagram_jackDiagramSignature κ hκ]
    exact (jackSignatureDiagram_rowLen_eq_zero _ le_rfl).symm
  · rw [Signature.snocZero_castSucc]
    rfl

/-- For fixed diagrams, all normalized translation path weights are
independent of the rank once both diagrams fit. -/
theorem jackTranslationPathWeight_jackDiagramSignature_eq_of_le {m n : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hmn : m ≤ n) (k : ℕ)
    (κ μ : YoungDiagram) (hκ : κ.colLen 0 ≤ m) (hμ : μ.colLen 0 ≤ m) :
    jackTranslationPathWeight θ k (jackDiagramSignature n κ) (jackDiagramSignature n μ) =
      jackTranslationPathWeight θ k (jackDiagramSignature m κ) (jackDiagramSignature m μ) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← jackDiagramSignature_snocZero κ (hκ.trans hmn),
      ← jackDiagramSignature_snocZero μ (hμ.trans hmn),
      jackTranslationPathWeight_snocZero hθ, ih]


private theorem jackE0_sum_C_mul {n : ℕ} {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (p : ι → JackPolynomial n) :
    jackE0 (∑ i ∈ s, C (a i) * p i) = ∑ i ∈ s, C (a i) * jackE0 (p i) := by
  unfold jackE0
  simp_rw [map_sum, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem iterateJackE0_sum_C_mul {n : ℕ} {ι : Type*} (k : ℕ) (s : Finset ι)
    (a : ι → ℝ) (p : ι → JackPolynomial n) :
    (jackE0^[k]) (∑ i ∈ s, C (a i) * p i) = ∑ i ∈ s, C (a i) * ((jackE0^[k]) (p i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, jackE0_sum_C_mul]
    simp only [Function.iterate_succ_apply']

private theorem iterateJackE0_eq_sum_signature {n : ℕ} (θ : ℝ) (P : Signature n → JackPolynomial n)
    (hlower : ∀ top : Signature n, jackE0 (P top) =
      ∑ i : top.LowerIndex, C (jackSpectralLoweringWeight θ top i.val) *
        P (top.lower i.val i.property))
    (k r : ℕ) (top : Signature n) (hdeg : rowSum top.val = k + r) :
    (jackE0^[k]) (P top) =
      ∑ bottom : SignatureOfDegree n r,
        C (jackTranslationPathWeight θ k top bottom.val) * P bottom.val := by
  induction k generalizing top with
  | zero =>
    let self : SignatureOfDegree n r := ⟨top, by simpa using hdeg⟩
    rw [Fintype.sum_eq_single self]
    · change P top = C (jackTranslationPathWeight θ 0 top top) * P top
      simp [jackTranslationPathWeight_zero]
    · intro b hb
      have hne : top ≠ b.val := fun h => hb (Subtype.ext h.symm)
      simp [jackTranslationPathWeight_zero, hne]
  | succ k ih =>
    have hchild (i : top.LowerIndex) :
        rowSum (top.lower i.val i.property).val = k + r := by
      have h := top.rowSum_lower_add_one i.val i.property
      omega
    rw [Function.iterate_succ_apply, hlower, iterateJackE0_sum_C_mul]
    simp_rw [fun i : top.LowerIndex => ih _ (hchild i), Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [jackTranslationPathWeight_succ, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← map_mul]

private theorem iterateJackE0_eq_zero_of_rowSum_lt {n : ℕ} (θ : ℝ)
    (P : Signature n → JackPolynomial n)
    (hlower : ∀ top : Signature n, jackE0 (P top) =
      ∑ i : top.LowerIndex, C (jackSpectralLoweringWeight θ top i.val) *
        P (top.lower i.val i.property))
    (k : ℕ) (top : Signature n) (hdeg : rowSum top.val < k) :
    (jackE0^[k]) (P top) = 0 := by
  induction k generalizing top with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply, hlower, iterateJackE0_sum_C_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := top.rowSum_lower_add_one i.val i.property
    rw [ih _ (by omega), mul_zero]

private theorem coeffJackTranslate_eq_sum_signature {n : ℕ} (θ : ℝ)
    (P : Signature n → JackPolynomial n)
    (hlower : ∀ top : Signature n, jackE0 (P top) =
      ∑ i : top.LowerIndex, C (jackSpectralLoweringWeight θ top i.val) *
        P (top.lower i.val i.property))
    (k r : ℕ) (top : Signature n) (hdeg : rowSum top.val = k + r) (x : Fin n → ℝ) :
    (jackTranslatePolynomial (P top) x).coeff k =
      ∑ bottom : SignatureOfDegree n r,
        (jackTranslationPathWeight θ k top bottom.val / (k.factorial : ℝ)) * eval x (P bottom.val) := by
  rw [coeff_jackTranslatePolynomial, iterateJackE0_eq_sum_signature θ P hlower k r top hdeg]
  simp only [map_sum, map_mul, eval_C]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem coeffJackTranslate_eq_zero_of_rowSum_lt {n : ℕ} (θ : ℝ)
    (P : Signature n → JackPolynomial n)
    (hlower : ∀ top : Signature n, jackE0 (P top) =
      ∑ i : top.LowerIndex, C (jackSpectralLoweringWeight θ top i.val) *
        P (top.lower i.val i.property))
    (k : ℕ) (top : Signature n) (hdeg : rowSum top.val < k) (x : Fin n → ℝ) :
    (jackTranslatePolynomial (P top) x).coeff k = 0 := by
  rw [coeff_jackTranslatePolynomial, iterateJackE0_eq_zero_of_rowSum_lt θ P hlower k top hdeg,
    map_zero, zero_div]

private theorem shift_eq_sum_signature {n : ℕ} (θ : ℝ)
    (P : Signature n → JackPolynomial n)
    (hlower : ∀ top : Signature n, jackE0 (P top) =
      ∑ i : top.LowerIndex, C (jackSpectralLoweringWeight θ top i.val) *
        P (top.lower i.val i.property))
    (y : ℝ) (top : Signature n) :
    eval₂Hom C (fun i => C y + X i) (P top) =
      ∑ k ∈ Finset.range (rowSum top.val + 1), C (y ^ k) *
        ∑ bottom : SignatureOfDegree n (rowSum top.val - k),
          C (jackTranslationPathWeight θ k top bottom.val / (k.factorial : ℝ)) *
            P bottom.val := by
  apply MvPolynomial.funext
  intro x
  have hshift : (eval x).comp (eval₂Hom C (fun i : Fin n => C y + X i)) =
      eval (fun i => x i + y) := by
    apply ringHom_ext <;> simp [add_comm]
  have hEval := DFunLike.congr_fun hshift (P top)
  change eval x (eval₂Hom C (fun i => C y + X i) (P top)) =
    eval (fun i => x i + y) (P top) at hEval
  rw [hEval, ← eval_jackTranslatePolynomial]
  let Q := jackTranslatePolynomial (P top) x
  change Q.eval y = _
  have hQ : Q.natDegree < rowSum top.val + 1 := by
    apply Nat.lt_succ_of_le
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    exact coeffJackTranslate_eq_zero_of_rowSum_lt θ P hlower k top hk x
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' hQ]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ rowSum top.val := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  have hd : rowSum top.val = k + (rowSum top.val - k) := (Nat.add_sub_of_le hk').symm
  rw [show Q.coeff k = _ from coeffJackTranslate_eq_sum_signature θ P hlower k _ top hd x]
  exact mul_comm _ _


/-- Iterated normalized lowering, grouped by the signatures of the remaining degree. -/
theorem iterate_jackE0_normalizedJackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (k r : ℕ) (top : Signature n) (hdeg : rowSum top.val = k + r) :
    (jackE0^[k]) (normalizedJackPolynomial θ hθ top) =
      ∑ bottom : SignatureOfDegree n r,
        C (jackTranslationPathWeight θ k top bottom.val) *
          normalizedJackPolynomial θ hθ bottom.val :=
  iterateJackE0_eq_sum_signature θ _ (jackE0_normalizedJackPolynomial hθ) k r top hdeg

/-- The common-translation coefficient of a normalized Jack, before evaluating
the remaining Jack polynomials at the chosen tuple. -/
theorem coeff_jackTranslatePolynomial_normalizedJackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (k r : ℕ) (top : Signature n) (hdeg : rowSum top.val = k + r) (x : Fin n → ℝ) :
    (jackTranslatePolynomial (normalizedJackPolynomial θ hθ top) x).coeff k =
      ∑ bottom : SignatureOfDegree n r,
        (jackTranslationPathWeight θ k top bottom.val / (k.factorial : ℝ)) *
          eval x (normalizedJackPolynomial θ hθ bottom.val) :=
  coeffJackTranslate_eq_sum_signature θ _ (jackE0_normalizedJackPolynomial hθ) k r top hdeg x

theorem coeff_jackTranslatePolynomial_normalizedJackPolynomial_eq_zero
    {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (k : ℕ) (top : Signature n)
    (hdeg : rowSum top.val < k) (x : Fin n → ℝ) :
    (jackTranslatePolynomial (normalizedJackPolynomial θ hθ top) x).coeff k = 0 :=
  coeffJackTranslate_eq_zero_of_rowSum_lt θ _ (jackE0_normalizedJackPolynomial hθ) k top hdeg x

/-- A common shift of a normalized Jack is its finite Taylor expansion in
normalized Jacks, with coefficients given by the lowering paths. -/
theorem translate_normalizedJackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (y : ℝ) :
    eval₂Hom C (fun i => C y + X i) (normalizedJackPolynomial θ hθ top) =
      ∑ k ∈ Finset.range (rowSum top.val + 1), C (y ^ k) *
        ∑ bottom : SignatureOfDegree n (rowSum top.val - k),
          C (jackTranslationPathWeight θ k top bottom.val / (k.factorial : ℝ)) *
            normalizedJackPolynomial θ hθ bottom.val :=
  shift_eq_sum_signature θ _ (jackE0_normalizedJackPolynomial hθ) y top

theorem translate_one_normalizedJackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) :
    eval₂Hom C (fun i => 1 + X i) (normalizedJackPolynomial θ hθ top) =
      ∑ k ∈ Finset.range (rowSum top.val + 1),
        ∑ bottom : SignatureOfDegree n (rowSum top.val - k),
          C (jackTranslationPathWeight θ k top bottom.val / (k.factorial : ℝ)) *
            normalizedJackPolynomial θ hθ bottom.val := by
  simpa only [map_one, one_pow, one_mul] using translate_normalizedJackPolynomial hθ top 1

end
end CircJacMoments
