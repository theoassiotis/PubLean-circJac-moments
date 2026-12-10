module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.LinearCombination

/-! The scalar Hua–Pickrell mass in the full admissible complex-shape range.
The real-line recurrence is the counterpart of the two integrations by parts
in the cosine–Laplace proof. It remains valid at all shapes `p > 1/2`. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CircJacMoments

/-- The one-coordinate Hua–Pickrell weight with shape `p + b I`. -/
def huaPickrellScalarWeight (p b x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-p) * Real.exp (2 * b * Real.arctan x)

private theorem one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

theorem huaPickrellScalarWeight_pos (p b x : ℝ) :
    0 < huaPickrellScalarWeight p b x :=
  mul_pos (Real.rpow_pos_of_pos (one_add_sq_pos x) _) (Real.exp_pos _)

private theorem continuous_huaPickrellScalarWeight (p b : ℝ) :
    Continuous (huaPickrellScalarWeight p b) := by
  unfold huaPickrellScalarWeight
  exact ((continuous_const.add (continuous_id.pow 2)).rpow_const
    (fun x => Or.inl (one_add_sq_pos x).ne')).mul (by fun_prop)

private theorem scalar_tilt_le (b x : ℝ) :
    Real.exp (2 * b * Real.arctan x) ≤ Real.exp (|b| * Real.pi) := by
  have ht : |Real.arctan x| ≤ Real.pi / 2 :=
    (abs_lt.mpr (Real.arctan_mem_Ioo x)).le
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |2 * b * Real.arctan x| := le_abs_self _
    _ = 2 * |b| * |Real.arctan x| := by simp [abs_mul]
    _ ≤ _ := by nlinarith [abs_nonneg b]

private theorem integrable_scalar_power {p : ℝ} (hp : 1 / 2 < p) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-p)) volume := by
  have hr : (Module.finrank ℝ ℝ : ℝ) < 2 * p := by
    simp only [Module.finrank_self, Nat.cast_one]
    linarith
  convert (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) hr) using 1
  funext x
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

theorem integrable_huaPickrellScalar (p b : ℝ) (hp : 1 / 2 < p) :
    Integrable (huaPickrellScalarWeight p b) volume := by
  refine ((integrable_scalar_power hp).const_mul (Real.exp (|b| * Real.pi))).mono'
    (continuous_huaPickrellScalarWeight p b).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (huaPickrellScalarWeight_pos p b x),
    huaPickrellScalarWeight, mul_comm (Real.exp (|b| * Real.pi))]
  exact mul_le_mul_of_nonneg_left (scalar_tilt_le b x) (by positivity)

private theorem abs_mul_scalar_le (p b x : ℝ) :
    |x * huaPickrellScalarWeight p b x| ≤
      Real.exp (|b| * Real.pi) * (1 + x ^ 2) ^ (-(p - 1 / 2)) := by
  have hx : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (abs_nonneg _) (one_add_sq_pos x).le).2
    rw [sq_abs]
    linarith
  rw [abs_mul, abs_of_pos (huaPickrellScalarWeight_pos p b x), huaPickrellScalarWeight]
  calc
    _ ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) * ((1 + x ^ 2) ^ (-p) * Real.exp (|b| * Real.pi)) :=
      mul_le_mul hx (mul_le_mul_of_nonneg_left (scalar_tilt_le b x) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add (one_add_sq_pos x)]
      have he : (1 / 2 : ℝ) + -p = -(p - 1 / 2) := by ring
      rw [he, mul_comm]

private theorem integrable_mul_scalar {p b : ℝ} (hp : 1 < p) :
    Integrable (fun x => x * huaPickrellScalarWeight p b x) volume := by
  have h : (1 / 2 : ℝ) < p - 1 / 2 := by linarith
  exact ((integrable_scalar_power h).const_mul (Real.exp (|b| * Real.pi))).mono'
    (continuous_id.mul (continuous_huaPickrellScalarWeight p b)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using abs_mul_scalar_le p b x)

private theorem hasDerivAt_scalar (p b x : ℝ) :
    HasDerivAt (huaPickrellScalarWeight p b)
      ((2 * b - 2 * p * x) * huaPickrellScalarWeight (p + 1) b x) x := by
  have hsq : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1 <;> norm_num [id_eq]
  have hp := hsq.rpow_const (p := -p) (Or.inl (one_add_sq_pos x).ne')
  have ht := (((Real.hasDerivAt_arctan' x).const_mul (2 * b)).exp)
  apply (hp.mul ht).congr_deriv
  simp only [huaPickrellScalarWeight, show -p - 1 = -(p + 1) by ring]
  have he : (1 + x ^ 2) ^ (-p) * (1 + x ^ 2)⁻¹ =
      (1 + x ^ 2) ^ (-(p + 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add (one_add_sq_pos x)]
    congr 1
    ring
  linear_combination (2 * b * Real.exp (2 * b * Real.arctan x)) * he

private theorem scalar_shift (p b x : ℝ) :
    (1 + x ^ 2) * huaPickrellScalarWeight (p + 1) b x = huaPickrellScalarWeight p b x := by
  unfold huaPickrellScalarWeight
  rw [← mul_assoc]
  conv_lhs =>
    arg 1
    arg 1
    rw [← Real.rpow_one (1 + x ^ 2)]
  rw [← Real.rpow_add (one_add_sq_pos x)]
  have he : (1 : ℝ) + -(p + 1) = -p := by ring
  rw [he]

private theorem hasDerivAt_mul_scalar (p b x : ℝ) :
    HasDerivAt (fun t => t * huaPickrellScalarWeight p b t)
      ((1 - 2 * p) * huaPickrellScalarWeight p b x +
        2 * p * huaPickrellScalarWeight (p + 1) b x +
        2 * b * (x * huaPickrellScalarWeight (p + 1) b x)) x := by
  apply ((hasDerivAt_id x).mul (hasDerivAt_scalar p b x)).congr_deriv
  simp only [id_eq, one_mul]
  linear_combination (-2 * p) * scalar_shift p b x

private theorem tendsto_mul_scalar_zero {p : ℝ} (hp : 1 / 2 < p) (b : ℝ)
    {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => 1 + x ^ 2) l atTop) :
    Tendsto (fun x => x * huaPickrellScalarWeight p b x) l (𝓝 0) := by
  have h : 0 < p - 1 / 2 := by linarith
  have ht := ((tendsto_rpow_neg_atTop h).comp hl).const_mul (Real.exp (|b| * Real.pi))
  rw [mul_zero] at ht
  exact squeeze_zero_norm (fun x => by simpa only [Real.norm_eq_abs, Function.comp_def] using abs_mul_scalar_le p b x) ht

private theorem scalarIntegral_recurrence (p b : ℝ) (hp : 1 / 2 < p) :
    (∫ x, huaPickrellScalarWeight (p + 1) b x) =
      (p * (2 * p - 1) / (2 * (p ^ 2 + b ^ 2))) * ∫ x, huaPickrellScalarWeight p b x := by
  let w := huaPickrellScalarWeight p b
  let w' := huaPickrellScalarWeight (p + 1) b
  let X (x : ℝ) := x * w' x
  have hi := integrable_huaPickrellScalar p b hp
  have hi' := integrable_huaPickrellScalar (p + 1) b (by linarith)
  have hX : Integrable X volume := integrable_mul_scalar (by linarith)
  have hTop : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hBot : Tendsto (fun x : ℝ => 1 + x ^ 2) atBot atTop := by
    simpa only [Function.comp_def, neg_sq] using hTop.comp tendsto_neg_atBot_atTop
  have h₁ : 2 * b * (∫ x, w' x) - 2 * p * (∫ x, X x) = 0 := by
    have he (x : ℝ) :
        (2 * b - 2 * p * x) * w' x = 2 * b * w' x - 2 * p * X x := by
      dsimp [X]
      ring
    have hD (x : ℝ) : HasDerivAt w (2 * b * w' x - 2 * p * X x) x := by
      rw [← he]
      exact hasDerivAt_scalar p b x
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hD
      ((hi'.const_mul _).sub (hX.const_mul _)) hi
    rwa [integral_sub (hi'.const_mul _) (hX.const_mul _), integral_const_mul, integral_const_mul] at h
  have h₂ : (1 - 2 * p) * (∫ x, w x) + 2 * p * (∫ x, w' x) +
      2 * b * (∫ x, X x) = 0 := by
    have hf : Integrable (fun x => (1 - 2 * p) * w x + 2 * p * w' x) volume :=
      (hi.const_mul (1 - 2 * p)).add (hi'.const_mul (2 * p))
    have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_mul_scalar p b)
      (hf.add (hX.const_mul (2 * b))) (tendsto_mul_scalar_zero hp b hBot)
      (tendsto_mul_scalar_zero hp b hTop)
    change (∫ x, (1 - 2 * p) * w x + 2 * p * w' x + 2 * b * X x) = 0 - 0 at h
    rwa [integral_add hf (hX.const_mul (2 * b)),
      integral_add (hi.const_mul (1 - 2 * p)) (hi'.const_mul (2 * p)),
      integral_const_mul, integral_const_mul, integral_const_mul, sub_zero] at h
  have hp0 : 0 < p := by linarith
  have hDen : 0 < 2 * (p ^ 2 + b ^ 2) := by positivity
  rw [← mul_div_right_comm, eq_div_iff hDen.ne']
  change (∫ x, w' x) * (2 * (p ^ 2 + b ^ 2)) = p * (2 * p - 1) * ∫ x, w x
  linear_combination p * h₂ + b * h₁

private theorem scalarIntegral_pos {p : ℝ} (hp : 1 / 2 < p) (b : ℝ) :
    0 < ∫ x, huaPickrellScalarWeight p b x := by
  apply integral_pos_of_integrable_nonneg_nonzero
    (continuous_huaPickrellScalarWeight p b)
    (integrable_huaPickrellScalar p b hp) (fun x => (huaPickrellScalarWeight_pos p b x).le)
  exact (huaPickrellScalarWeight_pos p b 0).ne'

private theorem integrable_sq_mul_scalar {q : ℝ} (hq : 3 / 2 < q) :
    Integrable (fun x => x ^ 2 * huaPickrellScalarWeight q 0 x) volume := by
  have hq' : (1 / 2 : ℝ) < q - 1 := by linarith
  have hq0 : (1 / 2 : ℝ) < q := by linarith
  refine ((integrable_huaPickrellScalar (q - 1) 0 hq').sub
    (integrable_huaPickrellScalar q 0 hq0)).congr (Eventually.of_forall fun x => ?_)
  have hh := scalar_shift (q - 1) 0 x
  rw [sub_add_cancel] at hh
  change huaPickrellScalarWeight (q - 1) 0 x - huaPickrellScalarWeight q 0 x =
    x ^ 2 * huaPickrellScalarWeight q 0 x
  rw [← hh]
  ring

private theorem scalarIntegral_sq {q : ℝ} (hq : 3 / 2 < q) :
    (∫ x, x ^ 2 * huaPickrellScalarWeight q 0 x) =
      (∫ x, huaPickrellScalarWeight q 0 x) / (2 * q - 3) := by
  let U := ∫ x, huaPickrellScalarWeight q 0 x
  let V := ∫ x, huaPickrellScalarWeight (q - 1) 0 x
  have hq' : (1 / 2 : ℝ) < q - 1 := by linarith
  have hq0 : (1 / 2 : ℝ) < q := by linarith
  have hstep := scalarIntegral_recurrence (q - 1) 0 hq'
  rw [sub_add_cancel] at hstep
  change U = _ * V at hstep
  have hcoeff : (q - 1) * (2 * (q - 1) - 1) / (2 * ((q - 1) ^ 2 + (0 : ℝ) ^ 2)) =
      (2 * q - 3) / (2 * (q - 1)) := by
    have hq1 : 0 < q - 1 := by linarith
    field_simp
    ring
  rw [hcoeff, ← mul_div_right_comm] at hstep
  have hstep' := (eq_div_iff (show (2 : ℝ) * (q - 1) ≠ 0 by positivity)).mp hstep
  have hfun : (fun x => x ^ 2 * huaPickrellScalarWeight q 0 x) =
      fun x => huaPickrellScalarWeight (q - 1) 0 x - huaPickrellScalarWeight q 0 x := by
    funext x
    have hh := scalar_shift (q - 1) 0 x
    rw [sub_add_cancel] at hh
    rw [← hh]
    ring
  rw [hfun, integral_sub (integrable_huaPickrellScalar _ _ hq') (integrable_huaPickrellScalar _ _ hq0)]
  change V - U = U / (2 * q - 3)
  apply (eq_div_iff (show (2 : ℝ) * q - 3 ≠ 0 by linarith)).mpr
  linear_combination -hstep'

/-- The normalized tilted mass tends to one as the symmetric weight
concentrates at zero. The second-moment estimate follows from its recurrence. -/
private theorem tendsto_scalarIntegral_ratio (b : ℝ) :
    Tendsto (fun q : ℝ =>
      (∫ x, huaPickrellScalarWeight q b x) / (∫ x, huaPickrellScalarWeight q 0 x))
      atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hNear : ∀ᶠ x : ℝ in 𝓝 0, |Real.exp (2 * b * Real.arctan x) - 1| < ε / 2 := by
    have hc : Continuous (fun x : ℝ => |Real.exp (2 * b * Real.arctan x) - 1|) := by fun_prop
    have ht := (hc.continuousAt (x := 0)).tendsto
    simp only [Real.arctan_zero, mul_zero, Real.exp_zero, sub_self, abs_zero] at ht
    exact ht.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨d, hd, hLoc⟩ := Metric.eventually_nhds_iff.mp hNear
  let D := (Real.exp (|b| * Real.pi) + 1) / d ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdom (x : ℝ) : |Real.exp (2 * b * Real.arctan x) - 1| ≤ ε / 2 + D * x ^ 2 := by
    by_cases hxd : |x| < d
    · have hh := hLoc (y := x) (by rwa [Real.dist_eq, sub_zero])
      exact hh.le.trans (le_add_of_nonneg_right (by positivity))
    · have hsq : d ^ 2 ≤ x ^ 2 := (pow_le_pow_left₀ hd.le (le_of_not_gt hxd) 2).trans_eq (sq_abs _)
      have hde : Real.exp (|b| * Real.pi) + 1 = D * d ^ 2 := by
        dsimp [D]
        field_simp
      calc
        _ ≤ |Real.exp (2 * b * Real.arctan x)| + |1| := abs_sub ..
        _ ≤ Real.exp (|b| * Real.pi) + 1 := by
          rw [abs_of_pos (Real.exp_pos _), abs_one]
          exact add_le_add (scalar_tilt_le b x) le_rfl
        _ = _ := hde
        _ ≤ D * x ^ 2 := mul_le_mul_of_nonneg_left hsq hD
        _ ≤ _ := le_add_of_nonneg_left (half_pos hε).le
  have hInv : Tendsto (fun q : ℝ => D / (2 * q - 3)) atTop (𝓝 0) := by
    have hShift : Tendsto (fun q : ℝ => 2 * q - 3) atTop atTop := by
      refine tendsto_atTop.mpr fun R => ?_
      filter_upwards [eventually_ge_atTop ((R + 3) / 2)] with q hq
      linarith
    have h := (tendsto_inv_atTop_zero.comp hShift).const_mul D
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using h
  filter_upwards [eventually_gt_atTop (3 / 2 : ℝ), hInv.eventually (gt_mem_nhds (half_pos hε))]
    with q hq hSmall
  have hq0 : (1 / 2 : ℝ) < q := by linarith
  let F := huaPickrellScalarWeight q b
  let W := huaPickrellScalarWeight q 0
  let U (x : ℝ) := x ^ 2 * W x
  let M := ∫ x, W x
  have hM : 0 < M := scalarIntegral_pos hq0 0
  have hF := integrable_huaPickrellScalar q b hq0
  have hW := integrable_huaPickrellScalar q 0 hq0
  have hU : Integrable U volume := integrable_sq_mul_scalar hq
  have hB : Integrable (fun x => ε / 2 * W x + D * U x) volume :=
    (hW.const_mul _).add (hU.const_mul _)
  have hBW : |(∫ x, F x) - M| ≤ ε / 2 * M + D * (M / (2 * q - 3)) := by
    have h := norm_integral_le_of_norm_le hB (Eventually.of_forall fun x : ℝ =>
      show ‖F x - W x‖ ≤ ε / 2 * W x + D * U x by
        have hw : 0 ≤ W x := (huaPickrellScalarWeight_pos q 0 x).le
        have he : F x - W x = W x * (Real.exp (2 * b * Real.arctan x) - 1) := by
          simp only [F, W, huaPickrellScalarWeight, mul_zero, zero_mul, Real.exp_zero, mul_one]
          ring
        rw [Real.norm_eq_abs, he, abs_mul, abs_of_nonneg hw]
        calc
          _ ≤ W x * (ε / 2 + D * x ^ 2) := mul_le_mul_of_nonneg_left (hdom x) hw
          _ = _ := by dsimp [U]; ring)
    rw [integral_add (hW.const_mul (ε / 2)) (hU.const_mul D), integral_const_mul,
      integral_const_mul, scalarIntegral_sq hq, Real.norm_eq_abs, integral_sub hF hW] at h
    exact h
  rw [Real.dist_eq]
  change |(∫ x, F x) / M - 1| < ε
  rw [show (∫ x, F x) / M - 1 = ((∫ x, F x) - M) / M by
    rw [sub_div, div_self hM.ne'], abs_div, abs_of_pos hM]
  calc
    _ ≤ (ε / 2 * M + D * (M / (2 * q - 3))) / M := div_le_div_of_nonneg_right hBW hM.le
    _ = ε / 2 + D / (2 * q - 3) := by field_simp
    _ < ε := by linarith

private theorem scalarIntegral_ratio_step {p : ℝ} (hp : 1 / 2 < p) (b : ℝ) :
    (∫ x, huaPickrellScalarWeight p b x) / (∫ x, huaPickrellScalarWeight p 0 x) =
      (1 + b ^ 2 / p ^ 2) * ((∫ x, huaPickrellScalarWeight (p + 1) b x) /
        (∫ x, huaPickrellScalarWeight (p + 1) 0 x)) := by
  rw [scalarIntegral_recurrence p b hp, scalarIntegral_recurrence p 0 hp]
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < 2 * p - 1 := by linarith
  have hp2 : 0 < p ^ 2 + b ^ 2 := by positivity
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  rw [mul_div_mul_comm, div_div_div_comm, div_self (mul_pos hp0 hp1).ne',
    one_div_div, ← mul_assoc]
  have hcoeff : (1 + b ^ 2 / p ^ 2) * (2 * p ^ 2 / (2 * (p ^ 2 + b ^ 2))) = 1 := by
    field_simp
  rw [hcoeff, one_mul]

private theorem gammaSeq_norm_ratio {p : ℝ} (hp : 0 < p) (b : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq (p : ℂ) n‖ ^ 2 /
      ‖Complex.GammaSeq ((p : ℂ) + (b : ℂ) * Complex.I) n‖ ^ 2 =
      ∏ j ∈ Finset.range (n + 1), (1 + b ^ 2 / (p + (j : ℝ)) ^ 2) := by
  let z : ℂ := (p : ℂ) + (b : ℂ) * Complex.I
  change ‖Complex.GammaSeq (p : ℂ) n‖ ^ 2 / ‖Complex.GammaSeq z n‖ ^ 2 = _
  have hz : z.re = p := by simp [z, Complex.mul_re]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h_num : ((n : ℝ) ^ p * (n.factorial : ℝ)) ^ 2 ≠ 0 := by positivity
  unfold Complex.GammaSeq
  simp only [norm_div, norm_mul, Complex.norm_prod, Complex.norm_natCast, div_pow]
  rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hn',
    Complex.norm_cpow_eq_rpow_re_of_pos hn', Complex.ofReal_re, hz]
  rw [div_div_div_comm, div_self h_num, one_div_div,
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hpj : 0 < p + (j : ℝ) := by positivity
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
  field_simp

private theorem tendsto_gamma_ratio_product {p : ℝ} (hp : 0 < p) (b : ℝ) :
    Tendsto (fun n : ℕ => ∏ j ∈ Finset.range (n + 1), (1 + b ^ 2 / (p + (j : ℝ)) ^ 2))
      atTop (𝓝 (Real.Gamma p ^ 2 / ‖Complex.Gamma ((p : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2)) := by
  let z : ℂ := (p : ℂ) + (b : ℂ) * Complex.I
  have hz : 0 < z.re := by simpa [z, Complex.mul_re]
  have hG : ‖Complex.Gamma z‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz))
  have h := ((Complex.GammaSeq_tendsto_Gamma (p : ℂ)).norm.pow 2).div
    ((Complex.GammaSeq_tendsto_Gamma z).norm.pow 2) hG
  rw [Complex.Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hp).le] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact gammaSeq_norm_ratio hp b hn

private theorem scalarIntegral_ratio {p : ℝ} (hp : 1 / 2 < p) (b : ℝ) :
    (∫ x, huaPickrellScalarWeight p b x) / (∫ x, huaPickrellScalarWeight p 0 x) =
      Real.Gamma p ^ 2 / ‖Complex.Gamma ((p : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
  let J (a : ℝ) := (∫ x, huaPickrellScalarWeight a b x) / (∫ x, huaPickrellScalarWeight a 0 x)
  let F (j : ℕ) := 1 + b ^ 2 / (p + (j : ℝ)) ^ 2
  have hprod (n : ℕ) : J p = (∏ j ∈ Finset.range n, F j) * J (p + (n : ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (1 / 2 : ℝ) < p + (n : ℝ) :=
        hp.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have h := scalarIntegral_ratio_step hn b
      change J (p + (n : ℝ)) = F n * J (p + (n : ℝ) + 1) at h
      rw [Nat.cast_succ, ← add_assoc, Finset.prod_range_succ, mul_assoc, ← h]
      exact ih
  have hShift : Tendsto (fun n : ℕ => p + ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hL := (tendsto_gamma_ratio_product (by linarith : 0 < p) b).mul
    ((tendsto_scalarIntegral_ratio b).comp hShift)
  rw [mul_one] at hL
  exact tendsto_nhds_unique tendsto_const_nhds (hL.congr fun n => (hprod (n + 1)).symm)

private theorem integral_beta_real {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ (s - 1) * (1 - x) ^ (t - 1)) =
      Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  have hb : Complex.betaIntegral (s : ℂ) (t : ℂ) =
      ↑(∫ x in Ioo (0 : ℝ) 1, x ^ (s - 1) * (1 - x) ^ (t - 1)) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [Complex.ofReal_mul]
    rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    push_cast
    rfl
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (by simpa using hs : 0 < (s : ℂ).re)
    (by simpa using ht : 0 < (t : ℂ).re)
  rw [hb, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  apply (eq_div_iff (Real.Gamma_pos_of_pos (add_pos hs ht)).ne').mpr
  rw [mul_comm, ← h]

private theorem integral_betaPrime_real {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ y in Ioi (0 : ℝ), y ^ (s - 1) * (1 + y) ^ (-(s + t))) =
      Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  let g (x : ℝ) := x / (1 - x)
  have himage : g '' Ioo 0 1 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact div_pos hx.1 (sub_pos.mpr hx.2)
    · intro hy
      change 0 < y at hy
      have h : 0 < 1 + y := by linarith
      refine ⟨y / (1 + y), ⟨div_pos hy h, (div_lt_one h).2 (by linarith)⟩, ?_⟩
      dsimp [g]
      field_simp
      ring
  have hD (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt g (1 / (1 - x) ^ 2) x := by
    convert (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) (sub_pos.mpr hx.2).ne' using 1
    · funext y
      rfl
    · simp only [id_eq, one_mul, mul_neg_one, sub_neg_eq_add]
      congr 1
      ring
  have hmono : MonotoneOn g (Ioo 0 1) := by
    intro x hx y hy hxy
    apply (div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).2
    nlinarith
  rw [← himage, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun x hx => (hD x hx).hasDerivWithinAt) hmono, ← integral_beta_real hs ht]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp [g]
  have hpos : 0 < 1 - x := sub_pos.mpr hx.2
  have he : 1 + x / (1 - x) = 1 / (1 - x) := by field_simp; ring
  rw [Real.div_rpow hx.1.le hpos.le, he, Real.div_rpow zero_le_one hpos.le,
    Real.one_rpow, Real.rpow_neg hpos.le]
  simp only [one_div, inv_inv]
  have hPow : (1 - x) ^ (s + t) = (1 - x) ^ 2 * (1 - x) ^ (s - 1) * (1 - x) ^ (t - 1) := by
    rw [← Real.rpow_natCast (1 - x) 2, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1
    ring
  rw [hPow]
  field_simp [(Real.rpow_pos_of_pos hpos (s - 1)).ne']

private theorem scalarIntegral_zero_beta {p : ℝ} (hp : 1 / 2 < p) :
    (∫ x, huaPickrellScalarWeight p 0 x) =
      Real.Gamma (1 / 2) * Real.Gamma (p - 1 / 2) / Real.Gamma p := by
  let g (x : ℝ) := (1 + x ^ 2) ^ (-p)
  have hfun : huaPickrellScalarWeight p 0 = g ∘ abs := by
    funext x
    simp [huaPickrellScalarWeight, g, sq_abs]
  have hsub : (∫ x in Ioi (0 : ℝ), g x) =
      (1 / 2 : ℝ) * ∫ y in Ioi (0 : ℝ), y ^ ((1 / 2 : ℝ) - 1) * (1 + y) ^ (-p) := by
    rw [← integral_comp_rpow_Ioi_of_pos (p := (1 / 2 : ℝ)) (by norm_num), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change 0 < y at hy
    simp only [smul_eq_mul, g]
    have hsq : (y ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      norm_num
    rw [hsq, mul_assoc]
  rw [hfun]
  change (∫ x : ℝ, g |x|) = _
  rw [integral_comp_abs, hsub]
  have hb := integral_betaPrime_real (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : 0 < p - 1 / 2)
  rw [show (1 / 2 : ℝ) + (p - 1 / 2) = p by ring] at hb
  rw [hb]
  ring

private theorem scalarIntegral_zero_gamma {p : ℝ} (hp : 1 / 2 < p) :
    (∫ x, huaPickrellScalarWeight p 0 x) =
      Real.pi * (2 : ℝ) ^ (2 - 2 * p) * Real.Gamma (2 * p - 1) / Real.Gamma p ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hγ := (Real.Gamma_pos_of_pos hp0).ne'
  have hd := Real.Gamma_mul_Gamma_add_half (p - 1 / 2)
  rw [sub_add_cancel, show 2 * (p - 1 / 2) = 2 * p - 1 by ring,
    show 1 - (2 * p - 1) = 2 - 2 * p by ring] at hd
  rw [scalarIntegral_zero_beta hp, Real.Gamma_one_half_eq]
  calc
    _ = (√Real.pi * (Real.Gamma (p - 1 / 2) * Real.Gamma p)) / Real.Gamma p ^ 2 := by
      field_simp
    _ = _ := by
      rw [hd]
      congr 1
      calc
        _ = (√Real.pi) ^ 2 * (2 : ℝ) ^ (2 - 2 * p) * Real.Gamma (2 * p - 1) := by ring
        _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le]

/-- The one-coordinate Hua–Pickrell mass for every admissible complex shape. -/
theorem integral_huaPickrellScalar (p b : ℝ) (hp : 1 / 2 < p) :
    (∫ x : ℝ, (1 + x ^ 2) ^ (-p) * Real.exp (2 * b * Real.arctan x)) =
      Real.pi * (2 : ℝ) ^ (2 - 2 * p) * Real.Gamma (2 * p - 1) /
        ‖Complex.Gamma ((p : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
  have hRatio := (div_eq_iff (scalarIntegral_pos hp 0).ne').mp (scalarIntegral_ratio hp b)
  change (∫ x, huaPickrellScalarWeight p b x) = _
  rw [hRatio, scalarIntegral_zero_gamma hp]
  have hp0 : 0 < p := by linarith
  have hγ := (Real.Gamma_pos_of_pos hp0).ne'
  have hz : 0 < ((p : ℂ) + (b : ℂ) * Complex.I).re := by simpa [Complex.mul_re]
  have hΓ := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz)
  field_simp

end CircJacMoments

end
