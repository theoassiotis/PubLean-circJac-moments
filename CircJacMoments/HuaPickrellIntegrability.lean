module

public import CircJacMoments.EnsembleMeasures
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Pi

/-! Product tail estimates for the labelled Hua–Pickrell density. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace CircJacMoments

theorem huaPickrellWeight_nonneg {N : ℕ} (β : ℝ) (τ : ℂ) (x : Tuple N) :
    0 ≤ huaPickrellWeight β τ x := by
  unfold huaPickrellWeight
  positivity

theorem abs_sub_rpow_le (a b β : ℝ) (hβ : 0 ≤ β) :
    |a - b| ^ β ≤ (1 + a ^ 2) ^ (β / 2) * (1 + b ^ 2) ^ (β / 2) := by
  have hs : |a - b| ^ (2 : ℝ) ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
    rw [Real.rpow_two, sq_abs]
    nlinarith [sq_nonneg (a * b + 1)]
  calc
    |a - b| ^ β = (|a - b| ^ (2 : ℝ)) ^ (β / 2) := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    _ ≤ ((1 + a ^ 2) * (1 + b ^ 2)) ^ (β / 2) :=
      Real.rpow_le_rpow (by positivity) hs (by positivity)
    _ = _ := Real.mul_rpow (by positivity) (by positivity)

private theorem tilt_le (τ : ℂ) (x : ℝ) :
    Real.exp (2 * τ.im * Real.arctan x) ≤ Real.exp (|τ.im| * Real.pi) := by
  have ht : |Real.arctan x| ≤ Real.pi / 2 :=
    (abs_lt.mpr (Real.arctan_mem_Ioo x)).le
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |2 * τ.im * Real.arctan x| := le_abs_self _
    _ = 2 * |τ.im| * |Real.arctan x| := by simp [abs_mul]
    _ ≤ _ := by nlinarith [abs_nonneg τ.im]

/-- The pair factors cancel the dimension-dependent power in the one-body factors. -/
theorem huaPickrellWeight_le_product {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 ≤ β)
    (τ : ℂ) (x : Tuple N) :
    huaPickrellWeight β τ x ≤
      Real.exp (|τ.im| * Real.pi) ^ N * ∏ j, (1 + x j ^ 2) ^ (-(τ.re + 1)) := by
  have hcast : (↑(N - 1) : ℝ) = (N : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (n := N) (m := 1) (by omega))
  have hpairs :
      (∏ p ∈ pairs N, |x p.1 - x p.2| ^ β) ≤
        ∏ j, (1 + x j ^ 2) ^ (β * ((N : ℝ) - 1) / 2) := by
    calc
      _ ≤ ∏ p ∈ pairs N, (1 + x p.1 ^ 2) ^ (β / 2) * (1 + x p.2 ^ 2) ^ (β / 2) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ =>
          abs_sub_rpow_le (x p.1) (x p.2) β hβ
      _ = _ := by
        rw [prod_pairs_mul (fun i => (1 + x i ^ 2) ^ (β / 2))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hcast]
        congr 1
        ring
  rw [huaPickrellWeight]
  calc
    _ ≤ (∏ j, (1 + x j ^ 2) ^ (β * ((N : ℝ) - 1) / 2)) *
        ∏ j, (1 + x j ^ 2) ^ (-τ.re - β * ((N : ℝ) - 1) / 2 - 1) *
          Real.exp (|τ.im| * Real.pi) := by
      refine mul_le_mul hpairs ?_ (by positivity) (by positivity)
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
        mul_le_mul_of_nonneg_left (tilt_le τ (x j)) (by positivity)
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← Finset.prod_mul_distrib,
        mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring

private theorem integrable_scalarTail {a : ℝ} (ha : 1 / 2 < a) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-a)) volume := by
  have hr : (Module.finrank ℝ ℝ : ℝ) < 2 * a := by
    simp only [Module.finrank_self, Nat.cast_one]
    linarith
  convert (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) hr) using 1
  funext x
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

private theorem integrable_productTail {N : ℕ} {a : ℝ} (ha : 1 / 2 < a) :
    Integrable (fun x : Tuple N => ∏ i, (1 + x i ^ 2) ^ (-a)) volume := by
  exact Integrable.fintype_prod (μ := fun _ : Fin N => volume) fun _ => integrable_scalarTail ha

theorem integrable_huaPickrellWeight {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {τ : ℂ} (hτ : -(1 / 2 : ℝ) < τ.re) :
    Integrable (huaPickrellWeight (N := N) β τ) volume := by
  by_cases hN : 0 < N
  swap
  · have hzero : N = 0 := by omega
    subst N
    simp
  refine ((integrable_productTail (N := N) (a := τ.re + 1) (by linarith)).const_mul
    (Real.exp (|τ.im| * Real.pi) ^ N)).mono' (measurable_huaPickrellWeight β τ).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (huaPickrellWeight_nonneg β τ x)]
  exact huaPickrellWeight_le_product hN hβ τ x

private theorem measurable_absPower (p : ℝ) : Measurable (absPower p) := by
  unfold absPower
  fun_prop

private theorem absPower_nonneg (p x : ℝ) : 0 ≤ absPower p x :=
  Real.rpow_nonneg (abs_nonneg _) _

private theorem integrable_absPower_scalarTail {a p : ℝ} (hp : 0 ≤ p) (h : p < 2 * a - 1) :
    Integrable (fun x : ℝ => absPower p x * (1 + x ^ 2) ^ (-a)) volume := by
  refine (integrable_scalarTail (a := a - p / 2) (by linarith)).mono'
    (((measurable_absPower p).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [] with x
  have hpow : absPower p x ≤ (1 + x ^ 2) ^ (p / 2) := by
    change |x| ^ p ≤ _
    calc
      _ = (|x| ^ (2 : ℝ)) ^ (p / 2) := by
        rw [← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        rw [Real.rpow_two, sq_abs]
        linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (absPower_nonneg _ _) (by positivity))]
  calc
    _ ≤ (1 + x ^ 2) ^ (p / 2) * (1 + x ^ 2) ^ (-a) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring

private theorem integrable_absPower_coordinate_productTail {N : ℕ} {a p : ℝ} (j : Fin N)
    (hp : 0 ≤ p) (h : p < 2 * a - 1) :
    Integrable (fun x : Tuple N => absPower p (x j) * ∏ i, (1 + x i ^ 2) ^ (-a)) volume := by
  let f (i : Fin N) (x : ℝ) :=
    (if i = j then absPower p x else 1) * (1 + x ^ 2) ^ (-a)
  have hf (i : Fin N) : Integrable (f i) volume := by
    by_cases hi : i = j
    · simpa [f, hi] using integrable_absPower_scalarTail hp h
    · simpa [f, hi] using integrable_scalarTail (a := a) (by linarith)
  convert (Integrable.fintype_prod (μ := fun _ : Fin N => volume) hf) using 1
  funext x
  simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

private theorem absPower_trace_le {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 0 ≤ p) (x : Tuple N) :
    absPower p (trace x) ≤ (N : ℝ) ^ p * ∑ j, absPower p (x j) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨j, hj, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin N => |x i|) Finset.univ_nonempty
  have htrace : |trace x| ≤ (N : ℝ) * |x j| := by
    calc
      _ ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, |x j| := Finset.sum_le_sum hmax
      _ = _ := by simp
  calc
    absPower p (trace x) ≤ ((N : ℝ) * |x j|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) htrace hp
    _ = (N : ℝ) ^ p * absPower p (x j) := Real.mul_rpow (by positivity) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => absPower_nonneg p (x i)) hj) (by positivity)

private theorem integrable_absPower_trace_productTail_nonneg {N : ℕ} (hN : 0 < N) {a p : ℝ}
    (hp : 0 ≤ p) (h : p < 2 * a - 1) :
    Integrable (fun x : Tuple N => absPower p (trace x) * ∏ i, (1 + x i ^ 2) ^ (-a)) volume := by
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin N))
    (fun j _ => integrable_absPower_coordinate_productTail j hp h)
  refine (hsum.const_mul ((N : ℝ) ^ p)).mono' ?_ ?_
  · exact (((measurable_absPower p).comp (by unfold trace; fun_prop)).mul
      (by fun_prop)).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (absPower_nonneg _ _) (by positivity))]
  simpa only [← Finset.sum_mul, ← mul_assoc] using
    mul_le_mul_of_nonneg_right (absPower_trace_le hN hp x)
      (show 0 ≤ ∏ i, (1 + x i ^ 2) ^ (-a) by positivity)

private theorem integrable_absPower_near_zero {p : ℝ} (hp : -1 < p) :
    Integrable ((Metric.ball (0 : ℝ) 1).indicator (absPower p)) volume := by
  apply IntegrableOn.integrable_indicator _ Metric.isOpen_ball.measurableSet
  refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure ℝ))
    (C := 1) (α := -p) (by simp) (by simpa using (neg_lt_neg hp)) ?_
    (measurable_absPower p).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (absPower_nonneg p x), one_mul, neg_neg, Real.norm_eq_abs]
  rfl

private theorem integrable_trace_singular_bound (N : ℕ) {a p : ℝ} (ha : 1 / 2 < a)
    (hp : -1 < p) :
    Integrable (fun x : Tuple (N + 1) =>
      (∏ j : Fin N, (1 + x j.succ ^ 2) ^ (-a)) *
        (Metric.ball (0 : ℝ) 1).indicator (absPower p) (trace x)) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
  have he : MeasurePreserving e
      (volume : Measure (Tuple (N + 1))) ((volume : Measure ℝ).prod (volume : Measure (Tuple N))) :=
    measurePreserving_piFinSuccAbove (fun _ => volume) 0
  let μ : Measure (Tuple N) := volume
  let ν : Measure ℝ := volume
  have hs : MeasurePreserving (fun z : Tuple N × ℝ => (z.1, z.2 + trace z.1))
      (μ.prod ν) (μ.prod ν) := by
    refine (MeasurePreserving.id μ).skew_product (g := fun x y => y + trace x) ?_ ?_
    · unfold Function.uncurry trace
      fun_prop
    · filter_upwards [] with x
      exact (measurePreserving_add_right ν (trace x)).map_eq
  have hprod := (integrable_productTail (N := N) ha).mul_prod (integrable_absPower_near_zero hp)
  have hcomp := ((hs.comp Measure.measurePreserving_swap).comp he).integrable_comp_of_integrable hprod
  convert hcomp using 1
  funext x
  simp [Function.comp_def, e, MeasurableEquiv.piFinSuccAbove, trace, Fin.sum_univ_succ, Fin.tail]

private theorem integrable_absPower_trace_productTail_neg (N : ℕ) {a p : ℝ} (ha : 1 / 2 < a)
    (hp : -1 < p) (hp' : p < 0) :
    Integrable (fun x : Tuple (N + 1) => absPower p (trace x) * ∏ i, (1 + x i ^ 2) ^ (-a)) volume := by
  refine ((integrable_productTail (N := N + 1) ha).add
    (integrable_trace_singular_bound N ha hp)).mono' ?_ ?_
  · exact (((measurable_absPower p).comp (by unfold trace; fun_prop)).mul
      (by fun_prop)).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (absPower_nonneg _ _) (by positivity))]
  by_cases hx : trace x ∈ Metric.ball (0 : ℝ) 1
  · simp only [Pi.add_apply, Set.indicator_of_mem hx]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [Fin.prod_univ_succ, mul_comm (∏ i : Fin N, (1 + x i.succ ^ 2) ^ (-a)), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine mul_le_of_le_one_right (absPower_nonneg _ _) ?_
    calc
      _ ≤ (1 : ℝ) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg (x 0)]) (by linarith)
      _ = 1 := Real.one_rpow _
  · have hx' : 1 ≤ |trace x| := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] using hx
    have hpow : absPower p (trace x) ≤ 1 := by
      simpa [absPower] using Real.rpow_le_rpow_of_nonpos zero_lt_one hx' hp'.le
    simp only [Pi.add_apply, Set.indicator_of_notMem hx, mul_zero, add_zero]
    exact mul_le_of_le_one_left (by positivity) hpow

/-- The full finite-dimensional moment range, including the singular trace powers. -/
theorem integrable_huaPickrellWeight_mul_absPower_trace {N : ℕ} (hN : 0 < N) {β : ℝ}
    (hβ : 0 ≤ β) {τ : ℂ} (hτ : -(1 / 2 : ℝ) < τ.re) {p : ℝ} (hp : -1 < p)
    (hp' : p < 2 * τ.re + 1) :
    Integrable (fun x : Tuple N => absPower p (trace x) * huaPickrellWeight β τ x) volume := by
  have ha : 1 / 2 < τ.re + 1 := by linarith
  have htail : Integrable
      (fun x : Tuple N => absPower p (trace x) * ∏ i, (1 + x i ^ 2) ^ (-(τ.re + 1))) volume := by
    by_cases h : 0 ≤ p
    · exact integrable_absPower_trace_productTail_nonneg hN h (by linarith)
    · cases N with
      | zero => omega
      | succ N => exact integrable_absPower_trace_productTail_neg N ha hp (lt_of_not_ge h)
  refine (htail.const_mul (Real.exp (|τ.im| * Real.pi) ^ N)).mono' ?_ ?_
  · exact (((measurable_absPower p).comp (by unfold trace; fun_prop)).mul
      (measurable_huaPickrellWeight β τ)).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (absPower_nonneg _ _) (huaPickrellWeight_nonneg ..))]
  simpa only [mul_left_comm] using
    mul_le_mul_of_nonneg_left (huaPickrellWeight_le_product hN hβ τ x) (absPower_nonneg p _)

theorem integrable_absPower_trace_huaPickrellLaw {N : ℕ} (hN : 0 < N) {β : ℝ}
    (hβ : 0 ≤ β) {τ : ℂ} (hτ : -(1 / 2 : ℝ) < τ.re) {p : ℝ} (hp : -1 < p)
    (hp' : p < 2 * τ.re + 1) :
    Integrable (fun x : Tuple N => absPower p (trace x)) (huaPickrellLaw N β τ) := by
  unfold huaPickrellLaw normalize
  apply Integrable.to_average
  rw [weightedLaw, Measure.restrict_univ,
    integrable_withDensity_iff_integrable_smul' (measurable_huaPickrellWeight β τ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (huaPickrellWeight_nonneg β τ _), smul_eq_mul, mul_comm] using
    integrable_huaPickrellWeight_mul_absPower_trace hN hβ hτ hp hp'

theorem huaPickrellRaw_mass_lt_top {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {τ : ℂ}
    (hτ : -(1 / 2 : ℝ) < τ.re) :
    weightedLaw Set.univ (huaPickrellWeight (N := N) β τ) Set.univ < ∞ := by
  rw [weightedLaw, Measure.restrict_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hi := (hasFiniteIntegral_iff_norm _).1 (integrable_huaPickrellWeight (N := N) hβ hτ).hasFiniteIntegral
  simpa only [Real.norm_eq_abs, abs_of_nonneg (huaPickrellWeight_nonneg β τ _)] using hi

end CircJacMoments
