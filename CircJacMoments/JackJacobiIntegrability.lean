module

public import CircJacMoments.JackRectangularComplement
public import CircJacMoments.LaguerreSelbergLimit
public import CBetaE.JackPolynomialProperties
import Mathlib.Tactic.Ring

/-! Real specialization and Jacobi integrability of the branching Jack
polynomials used in the complement argument for (38). -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace CircJacMoments

noncomputable section

/-- The monic branching Jack evaluation on a real tuple. -/
def monicJackReal {N : ℕ} (θ : ℝ) (hθ : 0 < θ) (top : CBetaE.Signature N) (x : Tuple N) : ℝ :=
  (CBetaE.jackEvaluation θ hθ top (fun i => (x i : ℂ))).re

private theorem monicJackReal_eq_sum {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (top : CBetaE.Signature N) (x : Tuple N) :
    monicJackReal θ hθ top x = ∑ a : CBetaE.FixedTopPattern top,
      a.toGTPattern.weight θ * ∏ i, x i ^ a.toGTPattern.rowIncrement i := by
  unfold monicJackReal CBetaE.jackEvaluation
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold CBetaE.jackMonomial
  have he : (∏ i : Fin N, (x i : ℂ) ^ a.toGTPattern.rowIncrement i) =
      ((∏ i : Fin N, x i ^ a.toGTPattern.rowIncrement i) : ℝ) := by
    norm_cast
  rw [he, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem monicJackReal_eq_eval_jackPolynomial {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (top : CBetaE.Signature N) (x : Tuple N) :
    monicJackReal θ hθ top x = MvPolynomial.eval x (CBetaE.jackPolynomial θ hθ top) := by
  rw [monicJackReal_eq_sum, CBetaE.eval_jackPolynomial]

theorem continuous_monicJackReal {N : ℕ} (θ : ℝ) (hθ : 0 < θ) (top : CBetaE.Signature N) :
    Continuous (monicJackReal θ hθ top) := by
  change Continuous (fun x : Tuple N => monicJackReal θ hθ top x)
  simp_rw [monicJackReal_eq_sum]
  fun_prop

theorem monicJackReal_pos {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (top : CBetaE.Signature N) (x : Tuple N) (hx : ∀ i, 0 < x i) :
    0 < monicJackReal θ hθ top x := by
  rw [monicJackReal_eq_eval_jackPolynomial]
  exact CBetaE.eval_jackPolynomial_pos θ hθ top x hx

theorem monicJackReal_nonneg {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (top : CBetaE.Signature N) (x : Tuple N) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ monicJackReal θ hθ top x := by
  rw [monicJackReal_eq_sum]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (a.toGTPattern.weight_pos hθ).le
    (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

theorem monicJackReal_le_oneEvaluation {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (top : CBetaE.Signature N) (x : Tuple N) (hx₀ : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i ≤ 1) :
    monicJackReal θ hθ top x ≤ monicJackReal θ hθ top (fun _ => 1) := by
  simp only [monicJackReal_eq_sum, one_pow, Finset.prod_const_one, mul_one]
  apply Finset.sum_le_sum
  intro a _
  have he : (∏ i : Fin N, x i ^ a.toGTPattern.rowIncrement i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (hx₀ i) _) (fun i _ => pow_le_one₀ (hx₀ i) (hx₁ i))
  exact mul_le_of_le_one_right (a.toGTPattern.weight_pos hθ).le he

abbrev zeroJackSignature (N : ℕ) : CBetaE.Signature N := CBetaE.constantSignature N 0

@[simp] theorem monicJackReal_zeroSignature (θ : ℝ) (hθ : 0 < θ) {N : ℕ} (x : Tuple N) :
    monicJackReal θ hθ (zeroJackSignature N) x = 1 := by
  simp [monicJackReal, CBetaE.jackEvaluation_constantSignature]

/-- The real rectangular complement in Forrester v1, equation (4.10). -/
theorem monicJackReal_rectangular_complement {N q : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : CBetaE.Signature N) (hq : ∀ i, top.val i ≤ q) (x : Tuple N) (hx : ∀ i, 0 < x i) :
    (∏ i, x i ^ q) * monicJackReal θ hθ top (fun i => (x i)⁻¹) =
      monicJackReal θ hθ (top.complement q) x := by
  have h := congrArg Complex.re (CBetaE.jackEvaluation_rectangular_complement hθ top hq
    (fun i => (x i : ℂ)) (fun i => Complex.ofReal_ne_zero.mpr (hx i).ne'))
  have he : (∏ i : Fin N, (x i : ℂ) ^ q) = ((∏ i : Fin N, x i ^ q) : ℝ) := by norm_cast
  rw [he] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_inv, monicJackReal] using h

theorem measurableSet_jacobiUnitBox (N : ℕ) : MeasurableSet (jacobiUnitBox N) := by
  have h : jacobiUnitBox N = ⋂ i : Fin N, (fun x : Tuple N => x i) ⁻¹' Ioc (0 : ℝ) 1 := by
    ext x
    simp [jacobiUnitBox]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)

/-- The ordinary Jacobi density without its normalizing factor. -/
def jacobiJackWeight {N : ℕ} (θ ν : ℝ) (m : ℕ) (x : Tuple N) : ℝ :=
  OV.Ensembles.vandermondePower (2 * θ) x * (∏ i, (x i) ^ ν) * ∏ i, (1 - x i) ^ m

theorem measurable_jacobiJackWeight {N : ℕ} (θ ν : ℝ) (m : ℕ) :
    Measurable (jacobiJackWeight (N := N) θ ν m) := by
  unfold jacobiJackWeight
  exact ((OV.Ensembles.measurable_vandermondePower (2 * θ) N).mul
    (Finset.measurable_fun_prod _ fun _ _ => by fun_prop)).mul
    (Finset.measurable_fun_prod _ fun _ _ => by fun_prop)

theorem jacobiReciprocalIntegral_eq_jacobiJackWeight (N : ℕ) (θ ν : ℝ) (m r : ℕ) :
    jacobiReciprocalIntegral N (2 * θ) ν m r =
      ∫ x in jacobiUnitBox N, reciprocalTrace x ^ r * jacobiJackWeight θ ν m x := by
  unfold jacobiReciprocalIntegral laguerreSelbergMultiplier jacobiJackWeight
  simp only [mul_assoc]

/-- The normalized Jack insertion is integrable on the Jacobi box. On
that box the Jack polynomial is bounded by its value at the all-ones tuple,
and the Laguerre density dominates the Jacobi weight up to `exp(N)`. -/
theorem integrableOn_jacobiJackWeight_mul_monicJack {N : ℕ} (hN : 0 < N) {θ ν : ℝ}
    (hθ : 0 < θ) (hν : -1 < ν) (m : ℕ) (top : CBetaE.Signature N) :
    IntegrableOn (fun x : Tuple N => jacobiJackWeight θ ν m x * monicJackReal θ hθ top x)
      (jacobiUnitBox N) := by
  have hβ : 0 < 2 * θ := by positivity
  have hν' : ((0 : ℕ) : ℝ) - 1 < ν := by simpa using hν
  have hi := (integrableOn_laguerreSelbergMultiplier_mul_exp (r := 0) hN hβ hν').mono_set
    (show jacobiUnitBox N ⊆ positiveBox N from fun _ hx i => (hx i).1)
  let C := (Real.exp 1) ^ N * monicJackReal θ hθ top (fun _ => 1)
  apply (hi.const_mul C).mono'
  · exact ((measurable_jacobiJackWeight θ ν m).mul
      (continuous_monicJackReal θ hθ top).measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_jacobiUnitBox N)] with x hx
  have h0 (i : Fin N) : 0 ≤ x i := (hx i).1.le
  have h1 (i : Fin N) : x i ≤ 1 := (hx i).2
  have hJ : 0 ≤ monicJackReal θ hθ top x := monicJackReal_nonneg θ hθ top x h0
  have hJ' := monicJackReal_le_oneEvaluation θ hθ top x h0 h1
  have hW : 0 ≤ OV.Ensembles.vandermondePower (2 * θ) x * ∏ i, (x i) ^ ν :=
    mul_nonneg (OV.Ensembles.vandermondePower_nonneg _ _)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (h0 i) _)
  have hCut0 : 0 ≤ ∏ i, (1 - x i) ^ m :=
    Finset.prod_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr (h1 i)) _
  have hCut : (∏ i, (1 - x i) ^ m) ≤ (Real.exp 1) ^ N * ∏ i, Real.exp (-x i) := by
    calc
      _ ≤ ∏ i, Real.exp 1 * Real.exp (-x i) := by
        apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (sub_nonneg.mpr (h1 i)) _)
        intro i _
        calc
          _ ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (h1 i)) (sub_le_self _ (h0 i))
          _ ≤ _ := by
            rw [← Real.exp_add, ← sub_eq_add_neg, Real.one_le_exp_iff]
            exact sub_nonneg.mpr (h1 i)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hExp : 0 ≤ (Real.exp 1) ^ N * ∏ i, Real.exp (-x i) :=
    mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  unfold jacobiJackWeight laguerreSelbergMultiplier
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hW hCut0) hJ)]
  simp only [pow_zero, one_mul]
  calc
    _ ≤ (OV.Ensembles.vandermondePower (2 * θ) x * ∏ i, (x i) ^ ν) *
        ((Real.exp 1) ^ N * ∏ i, Real.exp (-x i)) * monicJackReal θ hθ top (fun _ => 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hCut hW) hJ' hJ (mul_nonneg hW hExp)
    _ = _ := by
      dsimp [C]
      ring

end
end CircJacMoments
