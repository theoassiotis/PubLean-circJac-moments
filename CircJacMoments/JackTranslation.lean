module

public import CircJacMoments.JackDifferential
public import CircJacMoments.JackDualHookRatio
public import CircJacMoments.JackRectangularComplement
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Differentiating the rectangular complement turns the one-box raising
formula into the translation derivative of the original Jack. -/

@[expose] public section

open Finset MvPolynomial CBetaE Filter Set
open scoped BigOperators Classical Topology

namespace CircJacMoments

noncomputable section

theorem hasDerivAt_eval_along {n : ℕ} (p : JackPolynomial n) {f : ℝ → Fin n → ℝ}
    {d : Fin n → ℝ} {t : ℝ} (hf : ∀ i, HasDerivAt (fun s => f s i) (d i) t) :
    HasDerivAt (fun s => eval (f s) p) (∑ i, d i * eval (f t) (pderiv i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq =>
      simpa only [map_add, mul_add, sum_add_distrib] using hp.fun_add hq
  | mul_X p j hp =>
      convert hp.fun_mul (hf j) using 1
      · ext s
        simp
      · have ht (i : Fin n) : eval (f t) (pderiv i (p * X j)) =
            eval (f t) (pderiv i p) * f t j + if i = j then eval (f t) p else 0 := by
          rw [pderiv_mul]
          by_cases hij : i = j
          · subst i
            simp
          · simp [hij, pderiv_X_of_ne (Ne.symm hij)]
        simp_rw [ht, mul_add, sum_add_distrib]
        have hs :
            (∑ i : Fin n, d i * (if i = j then eval (f t) p else 0)) = d j * eval (f t) p := by
          simp_rw [mul_ite, mul_zero]
          simp
        rw [hs, sum_mul]
        congr 1
        · exact sum_congr rfl fun _ _ => by ring
        · ring

/-- Formal translation differentiation agrees with differentiating the
evaluation along a common shift of every coordinate. -/
theorem hasDerivAt_eval_jackE0 {n : ℕ} (p : JackPolynomial n)
    (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => eval (fun i => x i + s) p)
      (eval (fun i => x i + t) (jackE0 p)) t := by
  simpa only [jackE0, map_sum, one_mul] using
    hasDerivAt_eval_along p (d := fun _ => 1) (fun i => (hasDerivAt_id' t).const_add (x i))

private theorem eval_rectangular_complement {n q : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (hq : ∀ i, top.val i ≤ q) (x : Fin n → ℝ) (hx : ∀ i, x i ≠ 0) :
    (∏ i, x i ^ q) * eval (fun i => (x i)⁻¹) (jackPolynomial θ hθ (top.complement q)) =
      eval x (jackPolynomial θ hθ top) := by
  have hqq (i : Fin n) : (top.complement q).val i ≤ q := Nat.sub_le _ _
  have he : (top.complement q).complement q = top := Subtype.ext (complementRow_complement hq)
  have h := congrArg Complex.re (jackEvaluation_rectangular_complement hθ
    (top.complement q) hqq (fun i => (x i : ℂ)) (fun i => Complex.ofReal_ne_zero.mpr (hx i)))
  have hc (y : Fin n → ℝ) (p : JackPolynomial n) :
      eval₂ Complex.ofRealHom (fun i => (y i : ℂ)) p = (eval y p : ℂ) := by
    have hh : (eval₂Hom Complex.ofRealHom (fun i => (y i : ℂ))) =
        Complex.ofRealHom.comp (eval y) := by
      apply ringHom_ext <;> simp
    exact DFunLike.congr_fun hh p
  have hprod : (∏ i, (x i : ℂ) ^ q) = ((∏ i, x i ^ q) : ℝ) := by push_cast; rfl
  rw [he, ← eval₂_jackPolynomial, ← eval₂_jackPolynomial, hprod] at h
  simp only [← Complex.ofReal_inv, hc, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact h

private theorem eval_pderiv_rectangle {n q : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (x : Fin n → ℝ) (i : Fin n) (hx : x i ≠ 0) :
    eval x (pderiv i (jackPolynomial θ hθ (constantSignature n q))) =
      (q : ℝ) * eval x (jackPolynomial θ hθ (constantSignature n q)) * (x i)⁻¹ := by
  have h := congrArg (eval x) (jackEuler_rectangle hθ q i)
  simp only [jackEuler, map_mul, eval_X, eval_C] at h
  exact (eq_mul_inv_iff_mul_eq₀ hx).mpr (by rw [mul_comm]; exact h)

private theorem eval_translation_complement {n q : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (hq : ∀ i, top.val i ≤ q) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    eval x (jackE0 (jackPolynomial θ hθ top)) =
      (∏ i, x i ^ q) *
        eval (fun i => (x i)⁻¹)
          (C (q : ℝ) * jackP1 n * jackPolynomial θ hθ (top.complement q) -
            jackE2 (jackPolynomial θ hθ (top.complement q))) := by
  let P := jackPolynomial θ hθ top
  let Q := jackPolynomial θ hθ (top.complement q)
  let R := jackPolynomial θ hθ (constantSignature n q)
  let y (t : ℝ) (i : Fin n) := x i + t
  let z (t : ℝ) (i : Fin n) := (y t i)⁻¹
  have hy0 : y 0 = x := by ext i; simp [y]
  have hz0 : z 0 = fun i => (x i)⁻¹ := by rw [show z 0 = fun i => (y 0 i)⁻¹ from rfl, hy0]
  have hne : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, y t i ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have h : Continuous (fun t => x i + t) := continuous_const.add continuous_id
    filter_upwards [h.continuousAt.eventually_ne (x := (0 : ℝ)) (y := 0) (by simpa using (hx i).ne')] with t ht
    exact ht
  have hEq : (fun t => eval (y t) R * eval (z t) Q) =ᶠ[𝓝 0] (fun t => eval (y t) P) := by
    filter_upwards [hne] with t ht
    have h := eval_rectangular_complement hθ top hq (y t) ht
    simpa only [R, P, Q, z, jackPolynomial_constantSignature, eval_pow, eval_prod, eval_X,
      ← Finset.prod_pow] using h
  have hR := hasDerivAt_eval_jackE0 R x 0
  have hP := hasDerivAt_eval_jackE0 P x 0
  have hQ : HasDerivAt (fun t => eval (z t) Q)
      (∑ i, (-(x i)⁻¹ ^ 2) * eval (z 0) (pderiv i Q)) 0 := by
    apply hasDerivAt_eval_along
    intro i
    have h : HasDerivAt (fun t : ℝ => x i + t) (1 : ℝ) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add (x i)
    convert h.inv (by simpa using (hx i).ne') using 1
    simp only [add_zero, neg_div, one_div, inv_pow]
  change HasDerivAt (fun t => eval (y t) R) (eval (y 0) (jackE0 R)) 0 at hR
  change HasDerivAt (fun t => eval (y t) P) (eval (y 0) (jackE0 P)) 0 at hP
  have hd := hP.unique ((hR.fun_mul hQ).congr_of_eventuallyEq hEq.symm)
  rw [hy0, hz0] at hd
  rw [hd]
  have hR0 : eval x R = ∏ i, x i ^ q := by
    simp [R, jackPolynomial_constantSignature, ← Finset.prod_pow]
  simp only [jackE0, map_sum] at *
  simp_rw [show ∀ i, eval x (pderiv i R) = (q : ℝ) * eval x R * (x i)⁻¹ from
    fun i => eval_pderiv_rectangle hθ x i (hx i).ne']
  simp only [hR0, map_sub, map_mul, eval_C, jackP1, jackE2, jackEuler, map_sum, eval_X]
  have hs : (∑ i, -(x i)⁻¹ ^ 2 * eval (fun i => (x i)⁻¹) (pderiv i Q)) =
      -(∑ i, (x i)⁻¹ * ((x i)⁻¹ * eval (fun i => (x i)⁻¹) (pderiv i Q))) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs, ← mul_sum]
  change ((q : ℝ) * (∏ i, x i ^ q) * ∑ i, (x i)⁻¹) * eval (fun i => (x i)⁻¹) Q + _ = _
  dsimp only [Q]
  ring


theorem complement_canRaise_iff {n q : ℕ} (top : Signature n) (hq : ∀ i, top.val i ≤ q)
    (k : Fin n) :
    (top.complement q).CanRaise k.rev ↔ ∀ j : Fin n, k < j → top.val j < top.val k := by
  constructor
  · intro h j hj
    have hs := h j.rev (Fin.rev_lt_rev.mpr hj)
    change q - top.val k.rev.rev < q - top.val j.rev.rev at hs
    simp only [Fin.rev_rev] at hs
    have hqk := hq k
    have hqj := hq j
    omega
  · intro h j hj
    have hj' : k < j.rev := by simpa only [Fin.rev_rev] using (Fin.rev_lt_rev.mpr hj)
    have hs := h j.rev hj'
    change q - top.val k.rev.rev < q - top.val j.rev
    rw [Fin.rev_rev]
    have hqk := hq k
    have hqj := hq j.rev
    omega

theorem complement_lower_eq_raise {n q : ℕ} (top : Signature n) (hq : ∀ i, top.val i ≤ q)
    (k : Fin n) (hk : top.CanLower k) :
    (top.lower k hk).complement q =
      (top.complement q).raise k.rev ((complement_canRaise_iff top hq k).mpr hk.2) := by
  apply Subtype.ext
  funext j
  change (q - (top.lower k hk).val j.rev) = _
  rw [Signature.raise_val, Signature.lower_val]
  change q - (top.val j.rev - if j.rev = k then 1 else 0) =
    (q - top.val j.rev) + if j = k.rev then 1 else 0
  have he : j.rev = k ↔ j = k.rev := by constructor <;> intro h <;> simpa using congrArg Fin.rev h
  by_cases hj : j = k.rev
  · simp only [ite_eq_left (he.mpr hj), ite_eq_left hj]
    subst j
    simp only [Fin.rev_rev]
    have hp := hk.1
    have hqk := hq k
    omega
  · simp [hj, mt he.mp hj]

private theorem complement_raising_multiplier {n q : ℕ} (θ : ℝ) (top : Signature n)
    (hq : ∀ i, top.val i ≤ q) (k : Fin n) :
    (q : ℝ) - (top.complement q).val k.rev + θ * (k.rev.val : ℝ) =
      signatureSpectralNode θ top k := by
  have h : ((top.complement q).val k.rev : ℝ) = (q : ℝ) - top.val k := by
    change ((q - top.val k.rev.rev : ℕ) : ℝ) = _
    rw [Fin.rev_rev, Nat.cast_sub (hq k)]
  rw [h]
  unfold signatureSpectralNode
  rw [Fin.val_rev, show n - (k.val + 1) = n - 1 - k.val by omega]
  ring

private theorem complement_raising_zero_of_zero_row {n q : ℕ} (θ : ℝ) (top : Signature n)
    (i : (top.complement q).RaiseIndex) (h0 : top.val i.val.rev = 0) :
    (q : ℝ) - (top.complement q).val i.val + θ * (i.val.val : ℝ) = 0 := by
  have hi : i.val.val = 0 := by
    by_contra! hne
    have hn : 0 < n := Nat.zero_lt_of_lt i.val.isLt
    let j : Fin n := ⟨0, hn⟩
    have hji : j < i.val := Nat.pos_of_ne_zero hne
    have hc := i.property j hji
    change q - top.val i.val.rev < q - top.val j.rev at hc
    rw [h0, Nat.sub_zero] at hc
    exact (not_lt_of_ge (Nat.sub_le q _)) hc
  change (q : ℝ) - ((q - top.val i.val.rev : ℕ) : ℝ) + θ * (i.val.val : ℝ) = 0
  simp [h0, hi]

/-- The translation derivative of a monic Jack with the coefficients
expressed by the one-box Pieri rule of the rectangular complement. -/
theorem jackE0_jackPolynomial_of_complement {n q : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (hq : ∀ i, top.val i ≤ q) :
    jackE0 (jackPolynomial θ hθ top) =
      ∑ k : top.LowerIndex,
        C (signatureSpectralNode θ top k.val *
          oneBoxHookProduct θ (top.complement q) k.val.rev) *
          jackPolynomial θ hθ (top.lower k.val k.property) := by
  apply MvPolynomial.funext_set (fun _ => Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
  intro x hx
  have hx' (i : Fin n) : 0 < x i := hx i (Set.mem_univ _)
  rw [eval_translation_complement hθ top hq x hx']
  let μ := top.complement q
  let R := ∏ i, x i ^ q
  let y : Fin n → ℝ := fun i => (x i)⁻¹
  let A (i : μ.RaiseIndex) : ℝ := (q : ℝ) - μ.val i.val + θ * (i.val.val : ℝ)
  have hP : C (q : ℝ) * jackP1 n * jackPolynomial θ hθ μ - jackE2 (jackPolynomial θ hθ μ) =
      ∑ i : μ.RaiseIndex, C (A i * oneBoxHookProduct θ μ i.val) *
        jackPolynomial θ hθ i.raised := by
    rw [mul_assoc, jackP1, jackPolynomial_pieri_oneBox, jackE2_jackPolynomial, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [A, map_sub, map_add, map_mul]
    ring
  change R * eval y _ = _
  rw [hP, map_sum, mul_sum, map_sum]
  simp only [map_mul, eval_C]
  let f (i : μ.RaiseIndex) :=
    R * ((A i * oneBoxHookProduct θ μ i.val) * eval y (jackPolynomial θ hθ i.raised))
  let g (k : top.LowerIndex) :=
    (signatureSpectralNode θ top k.val * oneBoxHookProduct θ μ k.val.rev) *
      eval x (jackPolynomial θ hθ (top.lower k.val k.property))
  change (∑ i : μ.RaiseIndex, f i) = ∑ k : top.LowerIndex, g k
  let s := (univ : Finset μ.RaiseIndex).filter (fun i => 0 < top.val i.val.rev)
  have hfilter : (∑ i ∈ s, f i) = ∑ i : μ.RaiseIndex, f i := by
    apply sum_filter_of_ne
    intro i _ hne
    by_contra! h0
    have ha : A i = 0 := complement_raising_zero_of_zero_row θ top i (by omega)
    exact hne (by simp [f, ha])
  rw [← hfilter]
  symm
  let j (k : top.LowerIndex) : μ.RaiseIndex :=
    ⟨k.val.rev, (complement_canRaise_iff top hq k.val).mpr k.property.2⟩
  refine sum_bij (fun k _ => j k) ?_ ?_ ?_ ?_
  · intro k _
    exact mem_filter.mpr ⟨mem_univ _, by simpa [j] using k.property.1⟩
  · intro k _ l _ he
    apply Subtype.ext
    exact Fin.rev_injective (congrArg Subtype.val he)
  · intro i hi
    have hki : top.CanLower i.val.rev := ⟨(mem_filter.mp hi).2,
      (complement_canRaise_iff top hq i.val.rev).mp (by simpa using i.property)⟩
    refine ⟨⟨i.val.rev, hki⟩, mem_univ _, ?_⟩
    exact Subtype.ext (Fin.rev_rev _)
  · intro k _
    have hq' (i : Fin n) : (top.lower k.val k.property).val i ≤ q := (Nat.sub_le _ _).trans (hq i)
    have hc := eval_rectangular_complement hθ (top.lower k.val k.property) hq' x
      (fun i => (hx' i).ne')
    rw [complement_lower_eq_raise top hq] at hc
    change R * eval y (jackPolynomial θ hθ (j k).raised) = _ at hc
    have hm : A (j k) = signatureSpectralNode θ top k.val :=
      complement_raising_multiplier θ top hq k.val
    dsimp only [f, g]
    rw [hm, ← hc]
    ring


end

end CircJacMoments
