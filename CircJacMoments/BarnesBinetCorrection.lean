module

public import CircJacMoments.Binet
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The complex Binet correction to the compensated Gamma product in Dal
Borgo–Hovhannisyan–Rouault, Theorem 5.1. The geometric sum and dominated
convergence adapt `SineBetaMom.GammaShiftAsymptotic`. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CircJacMoments

/-- The Binet integrand in the Barnes–Binet function of Proposition 2.3. -/
def binetShiftIntegrand (β : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (binetKernel t : ℂ) *
    ((Complex.exp (-(t : ℂ) * z) - 1) / (Complex.exp ((t : ℂ) * (β : ℂ) / 2) - 1))

/-- Expanded form matching the integrand in `CircJacMoments.upsilon`. -/
theorem binetShiftIntegrand_eq (β : ℝ) (z : ℂ) (t : ℝ) :
    binetShiftIntegrand β z t =
      let u : ℂ := t
      (1 / (2 * u) - 1 / u ^ (2 : ℕ) + 1 / (u * (Complex.exp u - 1))) *
        ((Complex.exp (-u * z) - 1) / (Complex.exp (u * (β : ℂ) / 2) - 1)) := by
  unfold binetShiftIntegrand binetKernel
  push_cast
  rfl

/-- The finite partial sum of Binet shift corrections, as one integral. -/
def gammaShiftBinet (β : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), binetShiftIntegrand β z t *
    (1 - Complex.exp (-((β : ℂ) / 2 * (n : ℂ)) * (t : ℂ)))

private theorem binetShift_denominator_eq (β t : ℝ) :
    Complex.exp ((t : ℂ) * (β : ℂ) / 2) - 1 = (↑(Real.exp (β / 2 * t) - 1) : ℂ) := by
  rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]
  congr 2
  push_cast
  ring

private theorem binetShift_decay_eq (β r t : ℝ) :
    Complex.exp (-((β : ℂ) / 2 * (r : ℂ)) * (t : ℂ)) =
      (Real.exp (-(β / 2 * r) * t) : ℂ) := by
  push_cast
  rfl

private theorem binetShift_denominator_pos {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    0 < Real.exp (β / 2 * t) - 1 := by
  have ht' : 0 < β / 2 * t := by positivity
  linarith [Real.add_one_le_exp (β / 2 * t)]

private theorem norm_binetShiftIntegrand {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (z : ℂ) :
    ‖binetShiftIntegrand β z t‖ =
      |binetKernel t| * (‖Complex.exp (-(t : ℂ) * z) - 1‖ / (Real.exp (β / 2 * t) - 1)) := by
  rw [binetShiftIntegrand, norm_mul, norm_div, binetShift_denominator_eq,
    Complex.norm_of_nonneg (binetShift_denominator_pos hβ ht).le,
    Complex.norm_real, Real.norm_eq_abs]

private theorem norm_exp_sub_one_le_near {z : ℂ} {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1 / (‖z‖ + 1)) :
    ‖Complex.exp (-(t : ℂ) * z) - 1‖ ≤ 2 * t * ‖z‖ := by
  have hNorm : ‖-(t : ℂ) * z‖ = t * ‖z‖ := by
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg ht.le]
  have hSmall : ‖-(t : ℂ) * z‖ ≤ 1 := by
    rw [hNorm]
    have h := (le_div_iff₀ (show 0 < ‖z‖ + 1 by positivity)).mp ht'
    nlinarith only [h, ht.le]
  have h := Complex.exp_bound (n := 1) hSmall (by decide)
  simpa [abs_of_pos ht, Finset.sum_range_succ, mul_assoc, mul_comm, mul_left_comm] using h

private theorem norm_binetShiftIntegrand_le_near {β t : ℝ} (hβ : 0 < β) (z : ℂ)
    (ht : 0 < t) (ht' : t ≤ 1 / (‖z‖ + 1)) :
    ‖binetShiftIntegrand β z t‖ ≤ 6 * ‖z‖ / (β / 2) := by
  have hden : 0 < β / 2 * t := by positivity
  have hden_le : β / 2 * t ≤ Real.exp (β / 2 * t) - 1 := by
    linarith [Real.add_one_le_exp (β / 2 * t)]
  rw [norm_binetShiftIntegrand hβ ht]
  calc
    _ ≤ 3 * ((2 * t * ‖z‖) / (Real.exp (β / 2 * t) - 1)) := by
      exact mul_le_mul (abs_binetKernel_le ht)
        (div_le_div_of_nonneg_right (norm_exp_sub_one_le_near ht ht')
          (binetShift_denominator_pos hβ ht).le)
        (div_nonneg (norm_nonneg _) (binetShift_denominator_pos hβ ht).le) (by norm_num)
    _ ≤ 3 * ((2 * t * ‖z‖) / (β / 2 * t)) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hden hden_le)
        (by norm_num)
    _ = _ := by field_simp; ring

private theorem norm_binetShiftIntegrand_le_tail {β ε t : ℝ} (hβ : 0 < β) (z : ℂ)
    (hε : 0 < ε) (ht : ε ≤ t) :
    ‖binetShiftIntegrand β z t‖ ≤
      (3 / (1 - Real.exp (-(β / 2 * ε)))) *
        (Real.exp (-(z.re + β / 2) * t) + Real.exp (-(β / 2) * t)) := by
  let a : ℝ := β / 2
  let d : ℝ := 1 - Real.exp (-(a * ε))
  have ha : 0 < a := by dsimp [a]; positivity
  have hdp : 0 < d := by
    dsimp [d]
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos (mul_pos ha hε))
  have hle : d ≤ 1 - Real.exp (-(a * t)) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht ha.le))) _
  have hden : d * Real.exp (a * t) ≤ Real.exp (a * t) - 1 := by
    calc
      _ ≤ (1 - Real.exp (-(a * t))) * Real.exp (a * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = _ := by
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hnum : ‖Complex.exp (-(t : ℂ) * z) - 1‖ ≤ Real.exp (-(z.re * t)) + 1 := by
    calc
      _ ≤ ‖Complex.exp (-(t : ℂ) * z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = _ := by
        simp [Complex.norm_exp, Complex.mul_re]
        ring
  have ht0 := hε.trans_le ht
  rw [norm_binetShiftIntegrand hβ ht0]
  change _ ≤ (3 / d) * (Real.exp (-(z.re + a) * t) + Real.exp (-a * t))
  calc
    _ ≤ 3 * ((Real.exp (-(z.re * t)) + 1) / (Real.exp (a * t) - 1)) :=
      mul_le_mul (abs_binetKernel_le ht0)
        (div_le_div_of_nonneg_right hnum (binetShift_denominator_pos hβ ht0).le)
        (div_nonneg (norm_nonneg _) (binetShift_denominator_pos hβ ht0).le) (by norm_num)
    _ ≤ 3 * ((Real.exp (-(z.re * t)) + 1) / (d * Real.exp (a * t))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hdp (Real.exp_pos _)) hden)
        (by norm_num)
    _ = _ := by
      rw [show -(z.re + a) * t = -(z.re * t) + -(a * t) by ring, Real.exp_add,
        show -a * t = -(a * t) by ring, Real.exp_neg]
      field_simp
      ring_nf
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The Binet shift correction is absolutely integrable in the full admissible
half-plane. -/
theorem integrableOn_binetShiftIntegrand {β : ℝ} {z : ℂ} (hβ : 0 < β)
    (hz : -β / 2 < z.re) :
    IntegrableOn (binetShiftIntegrand β z) (Ioi (0 : ℝ)) := by
  let ε : ℝ := 1 / (‖z‖ + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hM : Measurable (binetShiftIntegrand β z) := by
    unfold binetShiftIntegrand binetKernel
    fun_prop
  have hNear : IntegrableOn (binetShiftIntegrand β z) (Ioc (0 : ℝ) ε) := by
    refine (integrableOn_const (C := 6 * ‖z‖ / (β / 2 : ℝ))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' hM.aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      norm_binetShiftIntegrand_le_near hβ z ht.1 ht.2
  have hTail : IntegrableOn (binetShiftIntegrand β z) (Ioi ε) := by
    have hrate₁ : -(z.re + β / 2) < 0 := by linarith
    have hrate₂ : -(β / 2) < 0 := by linarith
    let C := 3 / (1 - Real.exp (-(β / 2 * ε)))
    have hI : IntegrableOn (fun t : ℝ =>
        C * (Real.exp (-(z.re + β / 2) * t) + Real.exp (-(β / 2) * t))) (Ioi ε) :=
      ((integrableOn_exp_mul_Ioi hrate₁ ε).add (integrableOn_exp_mul_Ioi hrate₂ ε)).const_mul C
    exact hI.mono' hM.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => norm_binetShiftIntegrand_le_tail hβ z hε ht.le))
  rw [← Ioc_union_Ioi_eq_Ioi hε.le]
  exact hNear.union hTail

private theorem sum_exp_neg_succ {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (n : ℕ) :
    (∑ j ∈ Finset.range n,
      Complex.exp (-((β : ℂ) / 2 * ((j : ℂ) + 1)) * (t : ℂ))) =
      (1 - Complex.exp (-((β : ℂ) / 2 * (n : ℂ)) * (t : ℂ))) /
        (Complex.exp ((t : ℂ) * (β : ℂ) / 2) - 1) := by
  let a : ℂ := (β : ℂ) / 2
  let q : ℂ := Complex.exp (-(a * (t : ℂ)))
  have ha : 0 < β / 2 * t := by positivity
  have hq : q ≠ 1 := by
    have hqR : q = (Real.exp (-(β / 2 * t)) : ℂ) := by
      dsimp [q, a]
      push_cast
      rfl
    rw [hqR, ← Complex.ofReal_one]
    intro h
    exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)).ne (Complex.ofReal_inj.mp h)
  have hpow (j : ℕ) : Complex.exp (-(a * ((j : ℂ) + 1)) * (t : ℂ)) = q ^ j * q := by
    rw [show -(a * ((j : ℂ) + 1)) * (t : ℂ) =
      (j : ℂ) * (-(a * (t : ℂ))) + -(a * (t : ℂ)) by ring, Complex.exp_add, Complex.exp_nat_mul]
  have hN : Complex.exp (-(a * (n : ℂ)) * (t : ℂ)) = q ^ n := by
    rw [show -(a * (n : ℂ)) * (t : ℂ) = (n : ℂ) * (-(a * (t : ℂ))) by ring, Complex.exp_nat_mul]
  have hd : q * (Complex.exp ((t : ℂ) * (β : ℂ) / 2) - 1) = 1 - q := by
    rw [mul_sub, mul_one]
    congr 1
    dsimp [q, a]
    rw [← Complex.exp_add, show -((β : ℂ) / 2 * (t : ℂ)) + (t : ℂ) * (β : ℂ) / 2 = 0 by ring,
      Complex.exp_zero]
  have he : Complex.exp ((t : ℂ) * (β : ℂ) / 2) - 1 ≠ 0 := by
    rw [binetShift_denominator_eq]
    exact Complex.ofReal_ne_zero.mpr (binetShift_denominator_pos hβ ht).ne'
  change (∑ j ∈ Finset.range n, Complex.exp (-(a * ((j : ℂ) + 1)) * (t : ℂ))) =
    (1 - Complex.exp (-(a * (n : ℂ)) * (t : ℂ))) / _
  simp_rw [hpow, ← Finset.sum_mul, geom_sum_eq hq]
  rw [hN, div_mul_eq_mul_div]
  apply (div_eq_div_iff (sub_ne_zero.mpr hq) he).mpr
  rw [mul_assoc, hd]
  ring

/-- The Binet corrections for a finite Gamma product sum to the truncated
geometric-kernel integral. -/
theorem sum_binetCorrectionComplex_eq_gammaShiftBinet {β : ℝ} {z : ℂ}
    (hβ : 0 < β) (hz : -β / 2 < z.re) (n : ℕ) :
    (∑ j ∈ Finset.range n,
      (binetCorrectionComplex ((β : ℂ) / 2 * ((j : ℂ) + 1) + z) -
        binetCorrectionComplex ((β : ℂ) / 2 * ((j : ℂ) + 1)))) =
      gammaShiftBinet β z n := by
  let A (j : ℕ) : ℂ := (β : ℂ) / 2 * ((j : ℂ) + 1)
  have hreal (j : ℕ) : (A j).re = β / 2 * ((j : ℝ) + 1) := by
    have hcast : A j = ((β / 2 * ((j : ℝ) + 1) : ℝ) : ℂ) := by
      dsimp [A]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  have hbase (j : ℕ) : 0 < (A j).re := by
    rw [hreal]
    positivity
  have hshift (j : ℕ) : 0 < (A j + z).re := by
    rw [Complex.add_re, hreal]
    have hj : 0 ≤ β / 2 * (j : ℝ) := by positivity
    linarith
  let F (j : ℕ) (t : ℝ) : ℂ := (binetKernel t : ℂ) *
    (Complex.exp (-((A j + z) * (t : ℂ))) - Complex.exp (-(A j * (t : ℂ))))
  have hI (j : ℕ) : IntegrableOn (F j) (Ioi (0 : ℝ)) := by
    simp only [F, mul_sub]
    exact (integrableOn_binetCorrectionComplex (hshift j)).sub
      (integrableOn_binetCorrectionComplex (hbase j))
  have hterm (j : ℕ) : binetCorrectionComplex (A j + z) - binetCorrectionComplex (A j) =
      ∫ t in Ioi (0 : ℝ), F j t := by
    unfold binetCorrectionComplex
    rw [← integral_sub (integrableOn_binetCorrectionComplex (hshift j))
      (integrableOn_binetCorrectionComplex (hbase j))]
    simp only [F, mul_sub]
  change (∑ j ∈ Finset.range n,
    (binetCorrectionComplex (A j + z) - binetCorrectionComplex (A j))) = _
  simp only [hterm, gammaShiftBinet]
  rw [← integral_finsetSum (Finset.range n) (fun j _ => hI j)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hK (j : ℕ) : F j t =
      ((binetKernel t : ℂ) * (Complex.exp (-(t : ℂ) * z) - 1)) *
        Complex.exp (-((β : ℂ) / 2 * ((j : ℂ) + 1)) * (t : ℂ)) := by
    dsimp [F]
    rw [show -((A j + z) * (t : ℂ)) = -(t : ℂ) * z + -(A j * (t : ℂ)) by ring,
      Complex.exp_add]
    dsimp [A]
    ring_nf
  simp_rw [hK, ← Finset.mul_sum, sum_exp_neg_succ hβ ht]
  unfold binetShiftIntegrand
  ring

/-- Dominated convergence for the truncated Binet correction. -/
theorem tendsto_gammaShiftBinet {β : ℝ} {z : ℂ} (hβ : 0 < β) (hz : -β / 2 < z.re) :
    Tendsto (gammaShiftBinet β z) atTop (𝓝 (∫ t in Ioi (0 : ℝ), binetShiftIntegrand β z t)) := by
  have hI := integrableOn_binetShiftIntegrand hβ hz
  apply tendsto_integral_of_dominated_convergence (fun t => ‖binetShiftIntegrand β z t‖)
  · intro n
    have hContinuous : Continuous (fun t : ℝ =>
        1 - Complex.exp (-((β : ℂ) / 2 * (n : ℂ)) * (t : ℂ))) :=
      continuous_const.sub
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact hI.aestronglyMeasurable.mul hContinuous.aestronglyMeasurable
  · exact hI.norm
  · intro n
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have hE : Real.exp (-(β / 2 * (n : ℝ)) * t) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.le
    rw [norm_mul, ← Complex.ofReal_natCast n, binetShift_decay_eq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hE)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (Real.exp_pos _).le)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have hc : -(β / 2 * t) < 0 := neg_neg_of_pos (mul_pos (half_pos hβ) ht)
    have hE : Tendsto (fun n : ℕ => Real.exp (-(β / 2 * (n : ℝ)) * t)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc)
      exact h.congr fun n => by dsimp; congr 1; ring
    have hEc : Tendsto (fun n : ℕ =>
        Complex.exp (-((β : ℂ) / 2 * (n : ℂ)) * (t : ℂ))) atTop (𝓝 0) := by
      have h := tendsto_ofReal_iff.mpr hE
      simpa only [← Complex.ofReal_natCast, binetShift_decay_eq, Complex.ofReal_zero] using h
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℂ))).sub hEc).const_mul (binetShiftIntegrand β z t)

/-- The limit of the finite corrections is the Binet integral in `upsilon`. -/
theorem tendsto_sum_binetCorrectionComplex {β : ℝ} {z : ℂ}
    (hβ : 0 < β) (hz : -β / 2 < z.re) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      (binetCorrectionComplex ((β : ℂ) / 2 * ((j : ℂ) + 1) + z) -
        binetCorrectionComplex ((β : ℂ) / 2 * ((j : ℂ) + 1)))) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), binetShiftIntegrand β z t)) :=
  (tendsto_gammaShiftBinet hβ hz).congr fun n =>
    (sum_binetCorrectionComplex_eq_gammaShiftBinet hβ hz n).symm

end CircJacMoments

end
