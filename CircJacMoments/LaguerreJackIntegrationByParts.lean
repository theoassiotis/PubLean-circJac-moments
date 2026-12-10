module

public import CircJacMoments.LaguerreSelbergIntegrability
public import CBetaE.CircularJackDivisibility
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integration by parts for the Laguerre generator on symmetric polynomials.
Regularization of the Vandermonde gives smooth scalar slices. Pairing the
coordinate drifts before passing to the limit removes the collision
denominators even when the Vandermonde exponent is less than one. -/

@[expose] public section

open Filter MeasureTheory MvPolynomial Set
open scoped BigOperators ENNReal Topology

namespace CircJacMoments

noncomputable section

/-- The Laguerre diffusion generator, using the polynomial continuation of
each paired interaction through coordinate collisions. -/
def laguerreJackGenerator {N : ℕ} (θ ν : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℝ) : MvPolynomial (Fin N) ℝ :=
  (∑ i, (X i * pderiv i (pderiv i p.val) + C (ν + 1) * pderiv i p.val -
    CBetaE.jackEuler i p.val)) +
    C (2 * θ) * ∑ ij : {ij // ij ∈ CBetaE.circularPairs N}, CBetaE.circularJackPairQuotient p ij

private def laguerrePairGap {N : ℕ} (x : Tuple N) (ij : Fin N × Fin N) : ℝ :=
  x ij.1 - x ij.2

private def regularizedLaguerreVandermonde {N : ℕ} (θ ε : ℝ) (x : Tuple N) : ℝ :=
  ∏ ij ∈ CBetaE.circularPairs N, (laguerrePairGap x ij ^ 2 + ε) ^ θ

private def regularizedLaguerreWeight {N : ℕ} (θ ν ε : ℝ) (x : Tuple N) : ℝ :=
  regularizedLaguerreVandermonde θ ε x * ∏ i, x i ^ ν * Real.exp (-x i)

private def laguerreGrowth {N : ℕ} (x : Tuple N) : ℝ :=
  ∏ i, (1 + x i)

private theorem one_le_laguerreGrowth {N : ℕ} {x : Tuple N} (hx : x ∈ positiveBox N) :
    1 ≤ laguerreGrowth x :=
  Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (hx i).le

private theorem one_add_le_laguerreGrowth {N : ℕ} {x : Tuple N} (hx : x ∈ positiveBox N)
    (i : Fin N) : 1 + x i ≤ laguerreGrowth x := by
  classical
  unfold laguerreGrowth
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (by positivity [hx i])
    (Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right (hx j).le)

private theorem polynomial_abs_le_laguerreGrowth {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ m : ℕ, ∀ x ∈ positiveBox N,
      ‖MvPolynomial.eval x p‖ ≤ C₀ * laguerreGrowth x ^ m := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨‖c‖, norm_nonneg c, 0, fun x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨Cₚ, hCp, mₚ, hp⟩ := hp
    obtain ⟨C_q, hCq, m_q, hq⟩ := hq
    refine ⟨Cₚ + C_q, add_nonneg hCp hCq, max mₚ m_q, ?_⟩
    intro x hx
    have hG := one_le_laguerreGrowth hx
    rw [map_add]
    calc
      _ ≤ ‖MvPolynomial.eval x p‖ + ‖MvPolynomial.eval x q‖ := norm_add_le _ _
      _ ≤ Cₚ * laguerreGrowth x ^ mₚ + C_q * laguerreGrowth x ^ m_q := add_le_add (hp x hx) (hq x hx)
      _ ≤ (Cₚ + C_q) * laguerreGrowth x ^ max mₚ m_q := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_left _ _)) hCp)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_right _ _)) hCq)
  | mul_X p i hp =>
    obtain ⟨C₀, hC, m, hp⟩ := hp
    refine ⟨C₀, hC, m + 1, ?_⟩
    intro x hx
    have hxi : 0 < x i := hx i
    have hi : x i ≤ laguerreGrowth x := by linarith [one_add_le_laguerreGrowth hx i]
    rw [map_mul, norm_mul, MvPolynomial.eval_X, Real.norm_eq_abs (x i), abs_of_pos hxi,
      pow_succ, ← mul_assoc]
    exact mul_le_mul (hp x hx) hi hxi.le (by positivity [one_le_laguerreGrowth hx])

private theorem regularizedLaguerreWeight_nonneg {N : ℕ} {x : Tuple N}
    (hx : x ∈ positiveBox N) (θ ν : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ regularizedLaguerreWeight θ ν ε x := by
  unfold regularizedLaguerreWeight regularizedLaguerreVandermonde
  exact mul_nonneg
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (add_nonneg (sq_nonneg _) hε) _)
    (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hx i).le _) (Real.exp_pos _).le)

private theorem regularizedLaguerreVandermonde_le {N : ℕ} {θ ε : ℝ}
    (hθ : 0 ≤ θ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) {x : Tuple N} (hx : x ∈ positiveBox N) :
    regularizedLaguerreVandermonde θ ε x ≤
      laguerreGrowth x ^ (4 * θ * ((CBetaE.circularPairs N).card : ℝ)) := by
  have hA : 1 ≤ laguerreGrowth x := one_le_laguerreGrowth hx
  have hA₀ : 0 ≤ laguerreGrowth x := by linarith
  have hFactor (ij : Fin N × Fin N) :
      (laguerrePairGap x ij ^ 2 + ε) ^ θ ≤ laguerreGrowth x ^ (4 * θ) := by
    have hxi : 0 < x ij.1 := hx ij.1
    have hxj : 0 < x ij.2 := hx ij.2
    have hgap : laguerrePairGap x ij ^ 2 + ε ≤ ((1 + x ij.1) * (1 + x ij.2)) ^ 2 := by
      unfold laguerrePairGap
      have h₁ : |x ij.1 - x ij.2| ≤ x ij.1 + x ij.2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h₂ : (x ij.1 - x ij.2) ^ 2 ≤ (x ij.1 + x ij.2) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
      have h₃ : x ij.1 + x ij.2 + 1 ≤ (1 + x ij.1) * (1 + x ij.2) := by
        nlinarith [mul_nonneg hxi.le hxj.le]
      have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ x ij.1 + x ij.2 + 1) h₃ 2
      nlinarith
    have hab : (1 + x ij.1) * (1 + x ij.2) ≤ laguerreGrowth x ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (one_add_le_laguerreGrowth hx ij.1) (one_add_le_laguerreGrowth hx ij.2)
        (by positivity) hA₀
    have hgap' : laguerrePairGap x ij ^ 2 + ε ≤ laguerreGrowth x ^ (4 : ℕ) := by
      have := hgap.trans (pow_le_pow_left₀ (by positivity) hab 2)
      simpa only [← pow_mul] using this
    rw [Real.rpow_mul hA₀, Real.rpow_ofNat]
    exact Real.rpow_le_rpow (add_nonneg (sq_nonneg _) hε₀) hgap' hθ
  unfold regularizedLaguerreVandermonde
  calc
    _ ≤ ∏ _ ∈ CBetaE.circularPairs N, laguerreGrowth x ^ (4 * θ) :=
      Finset.prod_le_prod₀
        (fun _ _ => Real.rpow_nonneg (add_nonneg (sq_nonneg _) hε₀) _) (fun ij _ => hFactor ij)
    _ = _ := by rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hA₀]

private theorem integrableOn_laguerreGrowth_envelope {N : ℕ} {ν a : ℝ}
    (hν : -1 < ν) (ha : 0 ≤ a) :
    IntegrableOn (fun x : Tuple N => laguerreGrowth x ^ a * ∏ i, x i ^ ν * Real.exp (-x i))
      (positiveBox N) := by
  have hΓ (q : ℝ) (hq : -1 < q) :
      IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ q) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using (Real.GammaIntegral_convergent (s := q + 1) (by linarith))
  let F := fun t : ℝ => (1 + t) ^ a * (t ^ ν * Real.exp (-t))
  have hF : IntegrableOn F (Ioi 0) := by
    apply (((hΓ ν hν).add (hΓ (ν + a) (by linarith))).const_mul ((2 : ℝ) ^ a)).mono'
    · change AEStronglyMeasurable (fun t : ℝ => (1 + t) ^ a * (t ^ ν * Real.exp (-t))) _
      fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold F; positivity)]
    change (1 + t) ^ a * (t ^ ν * Real.exp (-t)) ≤
      (2 : ℝ) ^ a * (Real.exp (-t) * t ^ ν + Real.exp (-t) * t ^ (ν + a))
    rw [Real.rpow_add ht']
    calc
      _ ≤ (((2 : ℝ) ^ a) * (1 + t ^ a)) * (t ^ ν * Real.exp (-t)) := by
        gcongr
        exact OV.Ensembles.one_add_rpow_le t a ht'.le ha
      _ = _ := by ring
  have hBox : positiveBox N = univ.pi (fun _ : Fin N => Ioi (0 : ℝ)) := by
    ext x
    simp [positiveBox, Set.mem_pi]
  have hi : IntegrableOn (fun x : Tuple N => ∏ i, F (x i)) (positiveBox N) := by
    rw [IntegrableOn, hBox, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun _ : Fin N => hF)
  apply hi.congr
  filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
  unfold F laguerreGrowth
  rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun i _ => by positivity [hx i])]

private theorem exists_regularizedPolynomial_bound {N : ℕ} {θ ν : ℝ}
    (hθ : 0 ≤ θ) (hν : -1 < ν) (p : MvPolynomial (Fin N) ℝ) :
    ∃ G : Tuple N → ℝ, IntegrableOn G (positiveBox N) ∧
      ∀ (ε : ℝ) (_ : 0 ≤ ε) (_ : ε ≤ 1) (x : Tuple N) (_ : x ∈ positiveBox N),
        ‖MvPolynomial.eval x p * regularizedLaguerreWeight θ ν ε x‖ ≤ G x := by
  obtain ⟨C₀, hC₀, m, hmp⟩ := polynomial_abs_le_laguerreGrowth p
  let q := 4 * θ * ((CBetaE.circularPairs N).card : ℝ)
  have hq : 0 ≤ q := by positivity
  let G := fun x : Tuple N => C₀ * (laguerreGrowth x ^ ((m : ℝ) + q) *
    ∏ i, x i ^ ν * Real.exp (-x i))
  refine ⟨G, (integrableOn_laguerreGrowth_envelope (N := N) hν
    (add_nonneg (Nat.cast_nonneg m) hq)).const_mul C₀, ?_⟩
  intro ε hε₀ hε₁ x hx
  have hA : 0 < laguerreGrowth x := zero_lt_one.trans_le (one_le_laguerreGrowth hx)
  have hx₀ (i : Fin N) : 0 < x i := hx i
  rw [norm_mul, Real.norm_eq_abs (regularizedLaguerreWeight θ ν ε x),
    abs_of_nonneg (regularizedLaguerreWeight_nonneg hx θ ν hε₀)]
  calc
    _ ≤ (C₀ * laguerreGrowth x ^ m) * regularizedLaguerreWeight θ ν ε x :=
      mul_le_mul_of_nonneg_right (hmp x hx) (regularizedLaguerreWeight_nonneg hx θ ν hε₀)
    _ ≤ (C₀ * laguerreGrowth x ^ m) *
          (laguerreGrowth x ^ q * ∏ i, x i ^ ν * Real.exp (-x i)) := by
      unfold regularizedLaguerreWeight
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (regularizedLaguerreVandermonde_le hθ hε₀ hε₁ hx)
          (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hx₀ i).le _) (Real.exp_pos _).le))
        (by positivity)
    _ = G x := by
      unfold G
      rw [Real.rpow_add hA, Real.rpow_natCast]
      ring

private theorem measurable_regularizedLaguerreWeight {N : ℕ} (θ ν ε : ℝ) :
    Measurable (regularizedLaguerreWeight (N := N) θ ν ε) := by
  unfold regularizedLaguerreWeight regularizedLaguerreVandermonde laguerrePairGap
  fun_prop

private theorem integrableOn_regularizedPolynomial_mul_bounded {N : ℕ} {θ ν ε : ℝ}
    (hθ : 0 ≤ θ) (hν : -1 < ν) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (p : MvPolynomial (Fin N) ℝ) {g : Tuple N → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x ∈ positiveBox N, ‖g x‖ ≤ B) :
    IntegrableOn (fun x => g x * (MvPolynomial.eval x p * regularizedLaguerreWeight θ ν ε x))
      (positiveBox N) := by
  obtain ⟨G, hG, hDom⟩ := exists_regularizedPolynomial_bound hθ hν p
  apply (hG.const_mul B).mono'
  · exact (hg.mul ((MvPolynomial.continuous_eval p).measurable.mul
      (measurable_regularizedLaguerreWeight θ ν ε))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
  have h := hDom ε hε₀ hε₁ x hx
  rw [norm_mul]
  exact mul_le_mul (hbound x hx) h (norm_nonneg _) hB

private theorem integrableOn_regularizedPolynomial {N : ℕ} {θ ν ε : ℝ}
    (hθ : 0 ≤ θ) (hν : -1 < ν) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (p : MvPolynomial (Fin N) ℝ) :
    IntegrableOn (fun x => MvPolynomial.eval x p * regularizedLaguerreWeight θ ν ε x)
      (positiveBox N) := by
  simpa only [one_mul] using integrableOn_regularizedPolynomial_mul_bounded
    hθ hν hε₀ hε₁ p (g := fun _ => 1) measurable_const zero_le_one (by simp)

private def laguerreCoordinatePolynomial {N : ℕ} (ν : ℝ) (p : MvPolynomial (Fin N) ℝ)
    (i : Fin N) : MvPolynomial (Fin N) ℝ :=
  X i * pderiv i (pderiv i p) + C (ν + 1) * pderiv i p - CBetaE.jackEuler i p

private def laguerrePairSign {N : ℕ} (i : Fin N) (ij : Fin N × Fin N) : ℝ :=
  (if ij.1 = i then 1 else 0) - (if ij.2 = i then 1 else 0)

private def laguerrePairDenominator {N : ℕ} (ε : ℝ) (x : Tuple N) (ij : Fin N × Fin N) : ℝ :=
  laguerrePairGap x ij ^ 2 + ε

private def regularizedLaguerreCoordinateDerivative {N : ℕ} (θ ν ε : ℝ)
    (p : MvPolynomial (Fin N) ℝ) (i : Fin N) (x : Tuple N) : ℝ :=
  regularizedLaguerreWeight θ ν ε x *
    (MvPolynomial.eval x (laguerreCoordinatePolynomial ν p i) +
      2 * θ * MvPolynomial.eval x (CBetaE.jackEuler i p) *
        ∑ ij ∈ CBetaE.circularPairs N,
          laguerrePairSign i ij * (laguerrePairGap x ij / laguerrePairDenominator ε x ij))

private theorem integrableOn_regularizedLaguerreCoordinateDerivative {N : ℕ} {θ ν ε : ℝ}
    (hθ : 0 ≤ θ) (hν : -1 < ν) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (p : MvPolynomial (Fin N) ℝ) (i : Fin N) :
    IntegrableOn (regularizedLaguerreCoordinateDerivative θ ν ε p i) (positiveBox N) := by
  let term := fun (ij : Fin N × Fin N) (x : Tuple N) =>
    (laguerrePairDenominator ε x ij)⁻¹ *
      (MvPolynomial.eval x ((X ij.1 - X ij.2) * CBetaE.jackEuler i p) *
        regularizedLaguerreWeight θ ν ε x)
  have hterm (ij : Fin N × Fin N) : IntegrableOn (term ij) (positiveBox N) := by
    apply integrableOn_regularizedPolynomial_mul_bounded hθ hν hε₀.le hε₁
      ((X ij.1 - X ij.2) * CBetaE.jackEuler i p) (B := ε⁻¹)
    · unfold laguerrePairDenominator laguerrePairGap
      fun_prop
    · positivity
    · intro x _
      have hc : ε ≤ laguerrePairDenominator ε x ij := le_add_of_nonneg_left (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hε₀.le.trans hc))]
      exact inv_anti₀ hε₀ hc
  have hs : IntegrableOn (fun x => ∑ ij ∈ CBetaE.circularPairs N,
      (2 * θ * laguerrePairSign i ij) * term ij x) (positiveBox N) :=
    integrable_finsetSum _ fun ij _ => (hterm ij).const_mul _
  have h := (integrableOn_regularizedPolynomial hθ hν hε₀.le hε₁ (laguerreCoordinatePolynomial ν p i)).add hs
  refine h.congr (ae_of_all _ fun x => ?_)
  unfold term regularizedLaguerreCoordinateDerivative
  simp only [Pi.add_apply, map_mul, map_sub, MvPolynomial.eval_X]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, mul_comm (regularizedLaguerreWeight θ ν ε x)]
  congr 1
  refine Finset.sum_congr rfl fun ij _ => ?_
  unfold laguerrePairGap
  rw [div_eq_mul_inv]
  ring

private theorem hasDerivAt_update_eval_coordinate {N : ℕ} (y : Tuple N) (i j : Fin N) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Function.update y i u j) (if j = i then 1 else 0) t := by
  by_cases hji : j = i
  · subst j
    simpa only [Function.update_self, ite_true] using hasDerivAt_id' t
  · simp only [Function.update_of_ne hji, hji, ite_false]
    exact hasDerivAt_const t (y j)

private theorem hasDerivAt_laguerrePolynomialSlice {N : ℕ} (p : MvPolynomial (Fin N) ℝ)
    (y : Tuple N) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun u : ℝ => MvPolynomial.eval (Function.update y i u) p)
      (MvPolynomial.eval (Function.update y i t) (pderiv i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [pderiv_C, map_zero, MvPolynomial.eval_C] using hasDerivAt_const t c
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext u
      simp only [map_add, Pi.add_apply]
    · simp only [map_add]
  | mul_X p j hp =>
    have hj := hasDerivAt_update_eval_coordinate y i j t
    have h := hp.mul hj
    convert h using 1
    · funext u
      simp only [map_mul, MvPolynomial.eval_X, Pi.mul_apply]
    · rw [pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]
      by_cases hji : j = i
      · subst j
        simp only [pderiv_X_self, map_one, ite_true]
      · simp only [pderiv_X_of_ne hji, map_zero, hji, ite_false]

private theorem hasDerivAt_regularizedLaguerreVandermonde {N : ℕ} (θ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (y : Tuple N) (i : Fin N) (t : ℝ) :
    let x := Function.update y i t
    HasDerivAt (fun u : ℝ => regularizedLaguerreVandermonde θ ε (Function.update y i u))
      (regularizedLaguerreVandermonde θ ε x * (2 * θ *
        ∑ ij ∈ CBetaE.circularPairs N,
          laguerrePairSign i ij * (laguerrePairGap x ij / laguerrePairDenominator ε x ij))) t := by
  dsimp only
  let x := Function.update y i t
  let g := fun (ij : Fin N × Fin N) (u : ℝ) =>
    (laguerrePairDenominator ε (Function.update y i u) ij) ^ θ
  let d := fun ij : Fin N × Fin N => laguerrePairSign i ij *
    (laguerrePairGap x ij / laguerrePairDenominator ε x ij)
  have hfac (ij : Fin N × Fin N) : HasDerivAt (g ij) (g ij t * (2 * θ * d ij)) t := by
    have hgap : HasDerivAt (fun u : ℝ => laguerrePairGap (Function.update y i u) ij)
        (laguerrePairSign i ij) t :=
      (hasDerivAt_update_eval_coordinate y i ij.1 t).sub
        (hasDerivAt_update_eval_coordinate y i ij.2 t)
    have hden : 0 < laguerrePairDenominator ε x ij := lt_of_lt_of_le hε (le_add_of_nonneg_left (sq_nonneg _))
    have h := ((hgap.pow 2).add_const ε).rpow_const (p := θ) (Or.inl hden.ne')
    refine h.congr_deriv ?_
    change (2 : ℝ) * laguerrePairGap x ij ^ (2 - 1 : ℕ) * laguerrePairSign i ij * θ *
      (laguerrePairDenominator ε x ij) ^ (θ - 1) =
        (laguerrePairDenominator ε x ij) ^ θ * (2 * θ * d ij)
    rw [Real.rpow_sub hden, Real.rpow_one]
    simp only [d, Nat.reduceSub, pow_one, div_eq_mul_inv]
    ring
  have h := HasDerivAt.fun_finsetProd (u := CBetaE.circularPairs N) (fun ij _ => hfac ij)
  change HasDerivAt (fun u : ℝ => ∏ ij ∈ CBetaE.circularPairs N, g ij u)
    ((∏ ij ∈ CBetaE.circularPairs N, g ij t) *
      (2 * θ * ∑ ij ∈ CBetaE.circularPairs N, d ij)) t
  refine h.congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [smul_eq_mul, ← Finset.prod_erase_mul (CBetaE.circularPairs N) (fun ij => g ij t) hij]
  ring

private def regularizedLaguerreCoordinatePrimitive {N : ℕ} (θ ν ε : ℝ)
    (p : MvPolynomial (Fin N) ℝ) (i : Fin N) (x : Tuple N) : ℝ :=
  ((regularizedLaguerreVandermonde θ ε x * (x i ^ (ν + 1) * Real.exp (-x i))) *
    (∏ j ∈ Finset.univ.erase i, x j ^ ν * Real.exp (-x j))) *
    MvPolynomial.eval x (pderiv i p)

private theorem regularizedLaguerreWeight_split {N : ℕ} (θ ν ε : ℝ) (x : Tuple N) (i : Fin N) :
    regularizedLaguerreWeight θ ν ε x =
      (regularizedLaguerreVandermonde θ ε x * (x i ^ ν * Real.exp (-x i))) *
        ∏ j ∈ Finset.univ.erase i, x j ^ ν * Real.exp (-x j) := by
  unfold regularizedLaguerreWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

private theorem regularizedLaguerreCoordinatePrimitive_eq {N : ℕ} (θ ν ε : ℝ)
    (p : MvPolynomial (Fin N) ℝ) (i : Fin N) (x : Tuple N) (hx : x ∈ positiveBox N) :
    regularizedLaguerreCoordinatePrimitive θ ν ε p i x =
      MvPolynomial.eval x (CBetaE.jackEuler i p) * regularizedLaguerreWeight θ ν ε x := by
  unfold regularizedLaguerreCoordinatePrimitive CBetaE.jackEuler
  rw [regularizedLaguerreWeight_split θ ν ε x i, Real.rpow_add (hx i), Real.rpow_one, map_mul,
    MvPolynomial.eval_X]
  ring

private theorem integrableOn_regularizedLaguerreCoordinatePrimitive {N : ℕ} {θ ν ε : ℝ}
    (hθ : 0 ≤ θ) (hν : -1 < ν) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (p : MvPolynomial (Fin N) ℝ) (i : Fin N) :
    IntegrableOn (regularizedLaguerreCoordinatePrimitive θ ν ε p i) (positiveBox N) := by
  refine (integrableOn_regularizedPolynomial hθ hν hε₀ hε₁ (CBetaE.jackEuler i p)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
  exact (regularizedLaguerreCoordinatePrimitive_eq θ ν ε p i x hx).symm

private theorem hasDerivAt_laguerreOneBodyPrimitive (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u ^ (ν + 1) * Real.exp (-u))
      ((t ^ ν * Real.exp (-t)) * (ν + 1 - t)) t := by
  have hr := Real.hasDerivAt_rpow_const (p := ν + 1) (Or.inl ht.ne')
  have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa only [Pi.neg_apply, id_eq, mul_neg, mul_one] using ((hasDerivAt_id t).neg.exp)
  refine (hr.mul he).congr_deriv ?_
  rw [add_sub_cancel_right, Real.rpow_add ht, Real.rpow_one]
  ring

private theorem hasDerivAt_regularizedLaguerreCoordinatePrimitive {N : ℕ} (θ ν : ℝ)
    {ε : ℝ} (hε : 0 < ε) (p : MvPolynomial (Fin N) ℝ) (y : Tuple N) (i : Fin N)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => regularizedLaguerreCoordinatePrimitive θ ν ε p i (Function.update y i u))
      (regularizedLaguerreCoordinateDerivative θ ν ε p i (Function.update y i t)) t := by
  let B := ∏ j ∈ Finset.univ.erase i, y j ^ ν * Real.exp (-y j)
  let A := fun u : ℝ => regularizedLaguerreVandermonde θ ε (Function.update y i u)
  let Q := fun u : ℝ => MvPolynomial.eval (Function.update y i u) (pderiv i p)
  have hB (u : ℝ) : (∏ j ∈ Finset.univ.erase i,
      (Function.update y i u j) ^ ν * Real.exp (-(Function.update y i u j))) = B := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hfac : (fun u : ℝ => regularizedLaguerreCoordinatePrimitive θ ν ε p i
      (Function.update y i u)) =
      (fun u : ℝ => ((A u * (u ^ (ν + 1) * Real.exp (-u))) * B) * Q u) := by
    funext u
    simp only [regularizedLaguerreCoordinatePrimitive, Function.update_self, hB, A, Q]
  rw [hfac]
  have hA := hasDerivAt_regularizedLaguerreVandermonde θ hε y i t
  have hE := hasDerivAt_laguerreOneBodyPrimitive ν ht
  have hQ := hasDerivAt_laguerrePolynomialSlice (pderiv i p) y i t
  refine (((hA.mul hE).mul_const B).mul hQ).congr_deriv ?_
  simp only [regularizedLaguerreCoordinateDerivative, laguerreCoordinatePolynomial,
    regularizedLaguerreWeight_split θ ν ε (Function.update y i t) i, hB t, Function.update_self,
    map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, CBetaE.jackEuler, Pi.mul_apply]
  rw [Real.rpow_add ht, Real.rpow_one]
  ring

private theorem continuous_regularizedLaguerrePrimitiveSlice {N : ℕ} (θ : ℝ)
    {ν ε : ℝ} (hν : -1 < ν) (hε : 0 < ε) (p : MvPolynomial (Fin N) ℝ)
    (y : Tuple N) (i : Fin N) :
    Continuous (fun u : ℝ => regularizedLaguerreCoordinatePrimitive θ ν ε p i
      (Function.update y i u)) := by
  have hu : Continuous (fun t : ℝ => Function.update y i t) :=
    continuous_pi fun j => continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_update_eval_coordinate y i j t).continuousAt
  have hV : Continuous (fun u : ℝ => regularizedLaguerreVandermonde θ ε (Function.update y i u)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_regularizedLaguerreVandermonde θ hε y i t).continuousAt
  have hE : Continuous (fun u : ℝ => u ^ (ν + 1) * Real.exp (-u)) :=
    (Real.continuous_rpow_const (by linarith)).mul (Real.continuous_exp.comp continuous_neg)
  have hB : Continuous (fun u : ℝ => ∏ j ∈ Finset.univ.erase i,
      (Function.update y i u j) ^ ν * Real.exp (-(Function.update y i u j))) := by
    apply continuous_finsetProd
    intro j hj
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    exact continuous_const
  have hP := (MvPolynomial.continuous_eval (pderiv i p)).comp hu
  convert (((hV.mul hE).mul hB).mul hP) using 1
  funext u
  simp only [regularizedLaguerreCoordinatePrimitive, Function.update_self, Function.comp_def,
    Pi.mul_apply]

private theorem regularizedLaguerrePrimitiveSlice_zero {N : ℕ} (θ : ℝ)
    {ν : ℝ} (hν : -1 < ν) (ε : ℝ) (p : MvPolynomial (Fin N) ℝ) (y : Tuple N) (i : Fin N) :
    regularizedLaguerreCoordinatePrimitive θ ν ε p i (Function.update y i 0) = 0 := by
  have hν' : ν + 1 ≠ 0 := by linarith
  simp [regularizedLaguerreCoordinatePrimitive, Real.zero_rpow hν']

private theorem integral_positiveBox_coordinateDerivative_eq_zero {N : ℕ}
    (i : Fin N) {f g : Tuple N → ℝ}
    (hf : IntegrableOn f (positiveBox N)) (hg : IntegrableOn g (positiveBox N))
    (hd : ∀ (y : Tuple N) (t : ℝ), 0 < t →
      HasDerivAt (fun u : ℝ => f (Function.update y i u)) (g (Function.update y i t)) t)
    (hc : ∀ y : Tuple N, ContinuousAt (fun u : ℝ => f (Function.update y i u)) 0)
    (hz : ∀ y : Tuple N, f (Function.update y i 0) = 0) :
    (∫ x in positiveBox N, g x) = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    let ρ : Measure (Tuple n) := Measure.pi (fun _ : Fin n => μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hbox : (volume : Measure (Tuple (n + 1))).restrict (positiveBox (n + 1)) =
        Measure.pi (fun _ : Fin (n + 1) => μ) := by
      have hb : positiveBox (n + 1) = univ.pi (fun _ : Fin (n + 1) => Ioi (0 : ℝ)) := by
        ext x
        simp [positiveBox, Set.mem_pi]
      rw [hb, volume_pi, Measure.restrict_pi_pi]
    have hpres : MeasurePreserving e.symm (μ.prod ρ) (volume.restrict (positiveBox (n + 1))) := by
      rw [hbox]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).symm e
    have hf' : Integrable (fun z : ℝ × Tuple n => f (e.symm z)) (μ.prod ρ) :=
      (hpres.integrable_comp_emb e.symm.measurableEmbedding).2 hf
    have hg' : Integrable (fun z : ℝ × Tuple n => g (e.symm z)) (μ.prod ρ) :=
      (hpres.integrable_comp_emb e.symm.measurableEmbedding).2 hg
    rw [← hpres.integral_comp' g, integral_prod_symm _ hg']
    apply integral_eq_zero_of_ae
    filter_upwards [hf'.prod_left_ae, hg'.prod_left_ae] with y hfy hgy
    have hx (t : ℝ) : e.symm (t, y) = Function.update (e.symm (0, y)) i t := by
      funext j
      have he (u : ℝ) : e.symm (u, y) = i.insertNth u y := rfl
      rw [he, he]
      by_cases hj : j = i
      · subst j
        rw [Fin.insertNth_apply_same, Function.update_self]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Function.update_of_ne (Fin.succAbove_ne i k), Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_succAbove]
    have hd' (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun u : ℝ => f (e.symm (u, y))) (g (e.symm (t, y))) t := by
      rw [show (fun u : ℝ => f (e.symm (u, y))) =
        (fun u : ℝ => f (Function.update (e.symm (0, y)) i u)) from funext fun u => congrArg f (hx u),
        hx t]
      exact hd (e.symm (0, y)) t ht
    have hc' : ContinuousAt (fun u : ℝ => f (e.symm (u, y))) 0 := by
      rw [show (fun u : ℝ => f (e.symm (u, y))) =
        (fun u : ℝ => f (Function.update (e.symm (0, y)) i u)) from funext fun u => congrArg f (hx u)]
      exact hc (e.symm (0, y))
    have hz' : f (e.symm (0, y)) = 0 := by
      rw [hx, hz]
    have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd' hgy hfy
    exact (integral_Ioi_of_hasDerivAt_of_tendsto hc'.continuousWithinAt hd' hgy ht).trans
      (by simp only [hz', sub_zero, Pi.zero_apply])

private theorem integral_regularizedLaguerreCoordinateDerivative_eq_zero {N : ℕ} {θ ν ε : ℝ}
    (hθ : 0 ≤ θ) (hν : -1 < ν) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (p : MvPolynomial (Fin N) ℝ) (i : Fin N) :
    (∫ x in positiveBox N, regularizedLaguerreCoordinateDerivative θ ν ε p i x) = 0 := by
  apply integral_positiveBox_coordinateDerivative_eq_zero i
    (integrableOn_regularizedLaguerreCoordinatePrimitive hθ hν hε₀.le hε₁ p i)
    (integrableOn_regularizedLaguerreCoordinateDerivative hθ hν hε₀ hε₁ p i)
  · exact fun y _ ht => hasDerivAt_regularizedLaguerreCoordinatePrimitive θ ν hε₀ p y i ht
  · exact fun y => (continuous_regularizedLaguerrePrimitiveSlice θ hν hε₀ p y i).continuousAt
  · exact fun y => regularizedLaguerrePrimitiveSlice_zero θ hν ε p y i

private def laguerrePairRegularizedRatio {N : ℕ} (ε : ℝ) (x : Tuple N)
    (ij : Fin N × Fin N) : ℝ :=
  laguerrePairGap x ij ^ 2 / laguerrePairDenominator ε x ij

private theorem laguerrePairRegularizedRatio_nonneg_le_one {N : ℕ} {ε : ℝ}
    (hε : 0 < ε) (x : Tuple N) (ij : Fin N × Fin N) :
    0 ≤ laguerrePairRegularizedRatio ε x ij ∧ laguerrePairRegularizedRatio ε x ij ≤ 1 := by
  have hden : 0 < laguerrePairDenominator ε x ij :=
    lt_of_lt_of_le hε (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨div_nonneg (sq_nonneg _) hden.le, (div_le_one hden).2 ?_⟩
  exact le_add_of_nonneg_right hε.le

private theorem sum_mul_laguerrePairSign {N : ℕ} (f : Fin N → ℝ) (ij : Fin N × Fin N) :
    (∑ i, f i * laguerrePairSign i ij) = f ij.1 - f ij.2 := by
  classical
  simp only [laguerrePairSign, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_regularizedLaguerrePairDrift {N : ℕ}
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℝ) (ε : ℝ) (x : Tuple N) :
    (∑ i, MvPolynomial.eval x (CBetaE.jackEuler i p.val) *
      ∑ ij ∈ CBetaE.circularPairs N,
        laguerrePairSign i ij * (laguerrePairGap x ij / laguerrePairDenominator ε x ij)) =
    ∑ ij : {ij // ij ∈ CBetaE.circularPairs N}, laguerrePairRegularizedRatio ε x ij.val *
      MvPolynomial.eval x (CBetaE.circularJackPairQuotient p ij) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, sum_mul_laguerrePairSign]
  have h := congrArg (MvPolynomial.eval x) (CBetaE.circularJackPairQuotient_spec p ij)
  simp only [map_sub, map_mul, MvPolynomial.eval_X] at h
  change _ = laguerrePairGap x ij.val * _ at h
  rw [h, laguerrePairRegularizedRatio, pow_two]
  ring

private theorem sum_regularizedLaguerreCoordinateDerivative {N : ℕ} (θ ν ε : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℝ) (x : Tuple N) :
    (∑ i, regularizedLaguerreCoordinateDerivative θ ν ε p.val i x) =
      (∑ i, MvPolynomial.eval x (laguerreCoordinatePolynomial ν p.val i) *
        regularizedLaguerreWeight θ ν ε x) +
      2 * θ * ∑ ij : {ij // ij ∈ CBetaE.circularPairs N}, laguerrePairRegularizedRatio ε x ij.val *
        (MvPolynomial.eval x (CBetaE.circularJackPairQuotient p ij) *
          regularizedLaguerreWeight θ ν ε x) := by
  unfold regularizedLaguerreCoordinateDerivative
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  congr 1
  · rw [← Finset.sum_mul, mul_comm]
  · simp_rw [mul_assoc (2 * θ)]
    rw [← Finset.mul_sum, sum_regularizedLaguerrePairDrift p ε x]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    ring

private theorem regularizedLaguerreWeight_zero {N : ℕ} (θ ν : ℝ) (x : Tuple N) :
    regularizedLaguerreWeight θ ν 0 x = laguerreWeight (2 * θ) ν x := by
  unfold regularizedLaguerreWeight regularizedLaguerreVandermonde laguerreWeight
  congr 1
  refine Finset.prod_congr rfl fun ij _ => ?_
  change (laguerrePairGap x ij ^ 2 + 0) ^ θ = |laguerrePairGap x ij| ^ (2 * θ)
  rw [add_zero, Real.rpow_mul (abs_nonneg (laguerrePairGap x ij)), Real.rpow_ofNat, sq_abs]

private def laguerreRegularization (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem laguerreRegularization_pos (n : ℕ) : 0 < laguerreRegularization n := by
  unfold laguerreRegularization
  positivity

private theorem laguerreRegularization_le_one (n : ℕ) : laguerreRegularization n ≤ 1 := by
  unfold laguerreRegularization
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))

private theorem tendsto_laguerreRegularization :
    Tendsto laguerreRegularization atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

private theorem tendsto_regularizedLaguerreWeight {N : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (ν : ℝ) (x : Tuple N) :
    Tendsto (fun n : ℕ => regularizedLaguerreWeight θ ν (laguerreRegularization n) x)
      atTop (𝓝 (laguerreWeight (2 * θ) ν x)) := by
  rw [← regularizedLaguerreWeight_zero θ ν x]
  unfold regularizedLaguerreWeight regularizedLaguerreVandermonde
  apply Tendsto.mul_const
  apply tendsto_finsetProd
  intro ij _
  exact ((Real.continuous_rpow_const hθ).continuousAt.tendsto.comp
    (tendsto_laguerreRegularization.const_add (laguerrePairGap x ij ^ 2)))

private theorem ae_injective_laguerre_volume (N : ℕ) :
    ∀ᵐ x : Tuple N ∂(volume : Measure (Tuple N)).restrict (positiveBox N), Function.Injective x := by
  apply ae_restrict_of_ae
  have hp (i j : Fin N) (hij : i ≠ j) : ∀ᵐ x : Tuple N ∂volume, x i ≠ x j := by
    let f : Tuple N →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i - LinearMap.proj j
    have hf (x : Tuple N) : f x = x i - x j := rfl
    have hproper : LinearMap.ker f ≠ ⊤ := by
      intro he
      have hz : f (fun k => if k = i then 1 else 0) = 0 :=
        LinearMap.mem_ker.mp (by simp [he])
      simp [hf, hij.symm] at hz
    apply compl_mem_ae_iff.mpr
    have hs : {x : Tuple N | x i = x j} = (LinearMap.ker f : Set (Tuple N)) := by
      ext x
      simp [LinearMap.mem_ker, hf, sub_eq_zero]
    change (volume : Measure (Tuple N)) {x : Tuple N | x i = x j} = 0
    rw [hs]
    exact Measure.addHaar_submodule volume _ hproper
  have hall : ∀ᵐ x : Tuple N ∂volume, ∀ i j : Fin N, ∀ hij : i ≠ j, x i ≠ x j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij => hp i j hij
  exact hall.mono fun _ hx _ _ he => by by_contra hne; exact hx _ _ hne he

private theorem tendsto_laguerrePairRegularizedRatio {N : ℕ} {x : Tuple N}
    (hx : Function.Injective x) (ij : {ij // ij ∈ CBetaE.circularPairs N}) :
    Tendsto (fun n : ℕ => laguerrePairRegularizedRatio (laguerreRegularization n) x ij.val)
      atTop (𝓝 1) := by
  have hlt : ij.val.1 < ij.val.2 := (Finset.mem_filter.mp ij.property).2
  have hgap : laguerrePairGap x ij.val ≠ 0 := sub_ne_zero.mpr fun h => hlt.ne (hx h)
  have hnz : laguerrePairGap x ij.val ^ 2 ≠ 0 := pow_ne_zero _ hgap
  have hconst : Tendsto (fun _ : ℕ => laguerrePairGap x ij.val ^ 2) atTop
      (𝓝 (laguerrePairGap x ij.val ^ 2)) := tendsto_const_nhds
  have hh := hconst.div (tendsto_laguerreRegularization.const_add
    (laguerrePairGap x ij.val ^ 2)) (by rwa [add_zero])
  change Tendsto (fun n => laguerrePairGap x ij.val ^ 2 /
    (laguerrePairGap x ij.val ^ 2 + laguerreRegularization n)) atTop
      (𝓝 (laguerrePairGap x ij.val ^ 2 / (laguerrePairGap x ij.val ^ 2 + 0))) at hh
  simpa only [laguerrePairRegularizedRatio, laguerrePairDenominator, add_zero, div_self hnz] using hh

private theorem tendsto_integral_regularizedLaguerrePolynomial {N : ℕ} {θ ν : ℝ}
    (hθ : 0 ≤ θ) (hν : -1 < ν) (p : MvPolynomial (Fin N) ℝ) (g : ℕ → Tuple N → ℝ)
    (hgm : ∀ n, Measurable (g n))
    (hgb : ∀ n x, ‖g n x‖ ≤ 1)
    (hgt : ∀ᵐ x : Tuple N ∂(volume : Measure (Tuple N)).restrict (positiveBox N),
      Tendsto (fun n => g n x) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ∫ x in positiveBox N, g n x *
      (MvPolynomial.eval x p * regularizedLaguerreWeight θ ν (laguerreRegularization n) x))
      atTop (𝓝 (∫ x in positiveBox N, MvPolynomial.eval x p * laguerreWeight (2 * θ) ν x)) := by
  obtain ⟨G, hG, hDom⟩ := exists_regularizedPolynomial_bound hθ hν p
  apply tendsto_integral_of_dominated_convergence G
  · intro n
    exact ((hgm n).mul ((MvPolynomial.continuous_eval p).measurable.mul
      (measurable_regularizedLaguerreWeight θ ν _))).aestronglyMeasurable
  · exact hG
  · intro n
    filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hgb n x)).trans
      (hDom _ (laguerreRegularization_pos n).le (laguerreRegularization_le_one n) x hx)
  · filter_upwards [hgt] with x hx
    simpa only [one_mul] using (hx.mul ((tendsto_regularizedLaguerreWeight hθ ν x).const_mul
      (MvPolynomial.eval x p)))

/-- Every polynomial is integrable against the unnormalised Laguerre
weight on the positive box, on the full finite-measure range. -/
theorem integrableOn_eval_mul_laguerreWeight {N : ℕ} {θ ν : ℝ}
    (hθ : 0 ≤ θ) (hν : -1 < ν) (p : MvPolynomial (Fin N) ℝ) :
    IntegrableOn (fun x : Tuple N => MvPolynomial.eval x p * laguerreWeight (2 * θ) ν x)
      (positiveBox N) := by
  simpa only [regularizedLaguerreWeight_zero] using
    integrableOn_regularizedPolynomial hθ hν le_rfl zero_le_one p

private theorem measurable_laguerreWeight_twice {N : ℕ} (θ ν : ℝ) :
    Measurable (laguerreWeight (N := N) (2 * θ) ν) := by
  rw [← (funext (regularizedLaguerreWeight_zero (N := N) θ ν))]
  exact measurable_regularizedLaguerreWeight θ ν 0

private theorem laguerreWeight_twice_nonneg {N : ℕ} {x : Tuple N} (hx : x ∈ positiveBox N)
    (θ ν : ℝ) : 0 ≤ laguerreWeight (2 * θ) ν x := by
  rw [← regularizedLaguerreWeight_zero θ ν x]
  exact regularizedLaguerreWeight_nonneg hx θ ν le_rfl

/-- Integrability of the polynomial evaluation under the normalized,
labelled Laguerre law used in the proposition. -/
theorem integrable_eval_laguerreLaw {N : ℕ} {θ ν : ℝ}
    (hθ : 0 < θ) (hν : -1 < ν) (p : MvPolynomial (Fin N) ℝ) :
    Integrable (fun x : Tuple N => MvPolynomial.eval x p) (laguerreLaw N (2 * θ) ν) := by
  let raw := weightedLaw (positiveBox N) (laguerreWeight (2 * θ) ν)
  let μ := (volume : Measure (Tuple N)).restrict (positiveBox N)
  have hβ : 0 < 2 * θ := by positivity
  have hI : Integrable (fun x : Tuple N => MvPolynomial.eval x p) raw := by
    change Integrable _ (μ.withDensity (fun x => ENNReal.ofReal (laguerreWeight (2 * θ) ν x)))
    rw [integrable_withDensity_iff_integrable_smul'
      (measurable_laguerreWeight_twice θ ν).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integrableOn_eval_mul_laguerreWeight hθ.le hν p).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
    rw [ENNReal.toReal_ofReal (laguerreWeight_twice_nonneg hx θ ν), smul_eq_mul, mul_comm]
  change Integrable _ ((raw univ)⁻¹ • raw)
  apply hI.smul_measure (ENNReal.inv_ne_top.mpr ?_)
  have hraw : raw univ = ENNReal.ofReal (laguerreGammaMass N (2 * θ) ν) :=
    laguerreNormalization N (2 * θ) ν hβ hν
  rw [hraw]
  exact ENNReal.ofReal_ne_zero_iff.mpr (laguerreGammaMass_pos N hβ hν)

private theorem measurable_laguerrePairRegularizedRatio {N : ℕ} (ε : ℝ) (ij : Fin N × Fin N) :
    Measurable (fun x : Tuple N => laguerrePairRegularizedRatio ε x ij) := by
  unfold laguerrePairRegularizedRatio laguerrePairDenominator laguerrePairGap
  fun_prop

/-- The unnormalised Laguerre integral of the generator vanishes.
Coordinate integration by parts is first done at positive regularization. -/
theorem integral_eval_laguerreJackGenerator_mul_weight_eq_zero {N : ℕ} {θ ν : ℝ}
    (hθ : 0 ≤ θ) (hν : -1 < ν)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℝ) :
    (∫ x in positiveBox N, MvPolynomial.eval x (laguerreJackGenerator θ ν p) *
      laguerreWeight (2 * θ) ν x) = 0 := by
  let W := fun (m : ℕ) (x : Tuple N) => regularizedLaguerreWeight θ ν (laguerreRegularization m) x
  let V := laguerreWeight (N := N) (2 * θ) ν
  let c := fun i : Fin N => laguerreCoordinatePolynomial ν p.val i
  let q := fun ij : {ij // ij ∈ CBetaE.circularPairs N} => CBetaE.circularJackPairQuotient p ij
  let R := fun m (ij : {ij // ij ∈ CBetaE.circularPairs N}) (x : Tuple N) =>
    laguerrePairRegularizedRatio (laguerreRegularization m) x ij.val
  let F := fun (m : ℕ) (i : Fin N) => ∫ x in positiveBox N, MvPolynomial.eval x (c i) * W m x
  let G := fun m ij => ∫ x in positiveBox N, R m ij x * (MvPolynomial.eval x (q ij) * W m x)
  let A := fun i : Fin N => ∫ x in positiveBox N, MvPolynomial.eval x (c i) * V x
  let B := fun ij => ∫ x in positiveBox N, MvPolynomial.eval x (q ij) * V x
  have hRmeas (m : ℕ) (ij : {ij // ij ∈ CBetaE.circularPairs N}) : Measurable (R m ij) :=
    measurable_laguerrePairRegularizedRatio _ _
  have hRnorm (m : ℕ) (ij : {ij // ij ∈ CBetaE.circularPairs N}) (x : Tuple N) : ‖R m ij x‖ ≤ 1 := by
    have h := laguerrePairRegularizedRatio_nonneg_le_one (laguerreRegularization_pos m) x ij.val
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hIc (m : ℕ) (i : Fin N) : IntegrableOn (fun x => MvPolynomial.eval x (c i) * W m x)
      (positiveBox N) :=
    integrableOn_regularizedPolynomial hθ hν (laguerreRegularization_pos m).le
      (laguerreRegularization_le_one m) _
  have hIq (m : ℕ) (ij : {ij // ij ∈ CBetaE.circularPairs N}) :
      IntegrableOn (fun x => R m ij x * (MvPolynomial.eval x (q ij) * W m x)) (positiveBox N) :=
    integrableOn_regularizedPolynomial_mul_bounded hθ hν (laguerreRegularization_pos m).le
      (laguerreRegularization_le_one m) _ (hRmeas m ij) zero_le_one (fun x _ => hRnorm m ij x)
  have hIdentity (m : ℕ) : (∑ i, F m i) + 2 * θ * ∑ ij, G m ij = 0 := by
    have h := integral_finsetSum (μ := (volume : Measure (Tuple N)).restrict (positiveBox N))
      (Finset.univ : Finset (Fin N))
      (f := fun i x => regularizedLaguerreCoordinateDerivative θ ν (laguerreRegularization m) p.val i x)
      (fun i _ => integrableOn_regularizedLaguerreCoordinateDerivative hθ hν
        (laguerreRegularization_pos m) (laguerreRegularization_le_one m) p.val i)
    simp_rw [integral_regularizedLaguerreCoordinateDerivative_eq_zero hθ hν
      (laguerreRegularization_pos m) (laguerreRegularization_le_one m) p.val] at h
    simp only [Finset.sum_const_zero] at h
    simp_rw [sum_regularizedLaguerreCoordinateDerivative θ ν (laguerreRegularization m) p] at h
    change (∫ x in positiveBox N, (∑ i, MvPolynomial.eval x (c i) * W m x) +
      2 * θ * ∑ ij, R m ij x * (MvPolynomial.eval x (q ij) * W m x)) = 0 at h
    rw [integral_add (integrable_finsetSum _ fun i _ => hIc m i)
      ((integrable_finsetSum _ fun ij _ => hIq m ij).const_mul _), integral_const_mul,
      integral_finsetSum _ (fun i _ => hIc m i), integral_finsetSum _ (fun ij _ => hIq m ij)] at h
    exact h
  have hF (i : Fin N) : Tendsto (fun m => F m i) atTop (𝓝 (A i)) := by
    simpa only [F, A, W, V, one_mul] using
      tendsto_integral_regularizedLaguerrePolynomial hθ hν (c i) (fun _ _ => 1)
        (fun _ => measurable_const) (by simp) (ae_of_all _ fun _ => tendsto_const_nhds)
  have hG (ij : {ij // ij ∈ CBetaE.circularPairs N}) :
      Tendsto (fun m => G m ij) atTop (𝓝 (B ij)) :=
    tendsto_integral_regularizedLaguerrePolynomial hθ hν (q ij) (fun m => R m ij)
      (fun m => hRmeas m ij) (fun m x => hRnorm m ij x)
      ((ae_injective_laguerre_volume N).mono fun _ hx => tendsto_laguerrePairRegularizedRatio hx ij)
  have hlim := (tendsto_finsetSum Finset.univ (fun i _ => hF i)).add
    ((tendsto_finsetSum Finset.univ (fun ij _ => hG ij)).const_mul (2 * θ))
  have hzero : Tendsto (fun m => (∑ i, F m i) + 2 * θ * ∑ ij, G m ij) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr fun m => (hIdentity m).symm
  have hz : (∑ i, A i) + 2 * θ * ∑ ij, B ij = 0 := tendsto_nhds_unique hlim hzero
  have hL (x : Tuple N) : MvPolynomial.eval x (laguerreJackGenerator θ ν p) * V x =
    (∑ i, MvPolynomial.eval x (c i) * V x) +
      2 * θ * ∑ ij, MvPolynomial.eval x (q ij) * V x := by
    change MvPolynomial.eval x ((∑ i, c i) + C (2 * θ) * ∑ ij, q ij) * V x = _
    simp only [map_add, map_mul, MvPolynomial.eval_C, map_sum, add_mul, mul_assoc, Finset.sum_mul]
  change (∫ x in positiveBox N, MvPolynomial.eval x (laguerreJackGenerator θ ν p) * V x) = 0
  simp_rw [hL]
  have hIA (i : Fin N) : IntegrableOn (fun x => MvPolynomial.eval x (c i) * V x)
      (positiveBox N) := integrableOn_eval_mul_laguerreWeight hθ hν _
  have hIB (ij : {ij // ij ∈ CBetaE.circularPairs N}) :
      IntegrableOn (fun x => MvPolynomial.eval x (q ij) * V x) (positiveBox N) :=
    integrableOn_eval_mul_laguerreWeight hθ hν _
  rw [integral_add (integrable_finsetSum _ fun i _ => hIA i)
    ((integrable_finsetSum _ fun ij _ => hIB ij).const_mul _), integral_const_mul,
    integral_finsetSum _ (fun i _ => hIA i), integral_finsetSum _ (fun ij _ => hIB ij)]
  exact hz

/-- Stationarity of the Laguerre generator on symmetric polynomials for
the actual finite-rank Laguerre probability law. -/
theorem integral_eval_laguerreJackGenerator_eq_zero {N : ℕ} {θ ν : ℝ}
    (hθ : 0 < θ) (hν : -1 < ν)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℝ) :
    (∫ x : Tuple N, MvPolynomial.eval x (laguerreJackGenerator θ ν p) ∂laguerreLaw N (2 * θ) ν) = 0 := by
  let raw := weightedLaw (positiveBox N) (laguerreWeight (2 * θ) ν)
  let μ := (volume : Measure (Tuple N)).restrict (positiveBox N)
  have hRaw : (∫ x : Tuple N, MvPolynomial.eval x (laguerreJackGenerator θ ν p) ∂raw) = 0 := by
    change (∫ x, MvPolynomial.eval x (laguerreJackGenerator θ ν p) ∂
      μ.withDensity (fun x => ENNReal.ofReal (laguerreWeight (2 * θ) ν x))) = 0
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_laguerreWeight_twice θ ν).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integral_congr_ae ?_).trans (integral_eval_laguerreJackGenerator_mul_weight_eq_zero hθ.le hν p)
    filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
    rw [ENNReal.toReal_ofReal (laguerreWeight_twice_nonneg hx θ ν), smul_eq_mul, mul_comm]
  change (∫ x, MvPolynomial.eval x (laguerreJackGenerator θ ν p) ∂(raw univ)⁻¹ • raw) = 0
  rw [integral_smul_measure, hRaw, smul_zero]

end
end CircJacMoments
