module

public import CircJacMoments.HuaPickrellNormalization
public import CircJacMoments.AnalyticIntegral
import CircJacMoments.NullSets
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The holomorphic density in (18). Grouping the pair distances with the
one-body powers gives a nonpositive logarithm for the beta dependence. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace CircJacMoments

noncomputable section

def analyticHuaPickrellWeight {N : ℕ} (β τ : ℂ) (x : Tuple N) : ℂ :=
  (∏ p ∈ pairs N, Complex.cpow (|x p.1 - x p.2| : ℝ) β) *
    ∏ j, Complex.cpow (1 + (x j : ℂ) ^ (2 : ℕ))
      (-β * ((N : ℂ) - 1) / 2 - 1 - τ)

private def pairDistanceProduct {N : ℕ} (x : Tuple N) : ℝ :=
  ∏ p ∈ pairs N, |x p.1 - x p.2|

private def oneBodyProduct {N : ℕ} (x : Tuple N) : ℝ := ∏ j, (1 + x j ^ (2 : ℕ))

private theorem one_le_oneBodyProduct {N : ℕ} (x : Tuple N) : 1 ≤ oneBodyProduct x := by
  unfold oneBodyProduct
  exact Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (sq_nonneg _)

private theorem oneBodyProduct_pos {N : ℕ} (x : Tuple N) : 0 < oneBodyProduct x :=
  zero_lt_one.trans_le (one_le_oneBodyProduct x)

private theorem pairDistanceProduct_pos {N : ℕ} {x : Tuple N} (hx : Function.Injective x) :
    0 < pairDistanceProduct x := by
  apply Finset.prod_pos
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hlt.ne (hx h)))

private theorem pairDistanceProduct_le {N : ℕ} (x : Tuple N) :
    pairDistanceProduct x ≤ oneBodyProduct x ^ (((N : ℝ) - 1) / 2) := by
  rcases N with _ | N
  · simp [pairDistanceProduct, oneBodyProduct, pairs]
  have hcast : (↑(N + 1 - 1) : ℝ) = ((N + 1 : ℕ) : ℝ) - 1 := by simp
  calc
    _ ≤ ∏ p ∈ pairs (N + 1), (1 + x p.1 ^ 2) ^ ((1 : ℝ) / 2) *
        (1 + x p.2 ^ 2) ^ ((1 : ℝ) / 2) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
      simpa only [Real.rpow_one] using abs_sub_rpow_le (x p.1) (x p.2) 1 zero_le_one
    _ = _ := by
      rw [prod_pairs_mul (fun i => (1 + x i ^ 2) ^ ((1 : ℝ) / 2)), oneBodyProduct,
        ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hcast]
      congr 1
      ring

private def betaLog {N : ℕ} (x : Tuple N) : ℝ :=
  min (Real.log (pairDistanceProduct x) - ((N : ℝ) - 1) / 2 * Real.log (oneBodyProduct x)) 0

private def tauLog {N : ℕ} (x : Tuple N) : ℝ := -Real.log (oneBodyProduct x)

private theorem betaLog_nonpos {N : ℕ} (x : Tuple N) : betaLog x ≤ 0 := min_le_right _ _

private theorem tauLog_nonpos {N : ℕ} (x : Tuple N) : tauLog x ≤ 0 :=
  neg_nonpos.mpr (Real.log_nonneg (one_le_oneBodyProduct x))

private theorem betaLog_eq {N : ℕ} {x : Tuple N} (hx : Function.Injective x) :
    betaLog x = Real.log (pairDistanceProduct x) - ((N : ℝ) - 1) / 2 * Real.log (oneBodyProduct x) := by
  apply min_eq_left
  have H := Real.log_le_log (pairDistanceProduct_pos hx) (pairDistanceProduct_le x)
  rw [Real.log_rpow (oneBodyProduct_pos x)] at H
  exact sub_nonpos.mpr H

private theorem measurable_betaLog (N : ℕ) : Measurable (betaLog : Tuple N → ℝ) := by
  have hp : Measurable (pairDistanceProduct : Tuple N → ℝ) :=
    Finset.measurable_prod _ fun p _ => continuous_abs.measurable.comp
      ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2))
  have hb : Measurable (oneBodyProduct : Tuple N → ℝ) := by unfold oneBodyProduct; fun_prop
  exact (hp.log.sub (hb.log.const_mul _)).min measurable_const

private theorem measurable_tauLog (N : ℕ) : Measurable (tauLog : Tuple N → ℝ) := by
  unfold tauLog oneBodyProduct
  fun_prop

private theorem ae_injective_volume (N : ℕ) : ∀ᵐ x : Tuple N ∂volume, Function.Injective x := by
  have h (i j : Fin N) (hij : i ≠ j) : ∀ᵐ x : Tuple N ∂volume, x i ≠ x j := by
    let f : Tuple N →ₗ[ℝ] ℝ :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i - LinearMap.proj j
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
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij => h i j hij
  exact hall.mono fun _ hx _ _ he => by by_contra hne; exact hx _ _ hne he

private theorem analyticHuaPickrellWeight_eq_exp {N : ℕ} (β τ : ℂ) {x : Tuple N}
    (hx : Function.Injective x) : analyticHuaPickrellWeight β τ x =
      Complex.exp (β * (betaLog x : ℂ) + (1 + τ) * (tauLog x : ℂ)) := by
  have hp (p : Fin N × Fin N) (hpair : p ∈ pairs N) : 0 < |x p.1 - x p.2| := by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpair).2
    exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hlt.ne (hx h)))
  have hpair (p : Fin N × Fin N) (h : p ∈ pairs N) :
      Complex.cpow (|x p.1 - x p.2| : ℝ) β =
        Complex.exp ((Real.log |x p.1 - x p.2| : ℂ) * β) := by
    change (↑|x p.1 - x p.2| : ℂ) ^ β = _
    rw [Complex.ofReal_log (hp p h).le, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hp p h).ne')]
  have hbody (j : Fin N) : 0 < 1 + x j ^ (2 : ℕ) := by positivity
  let z := -β * ((N : ℂ) - 1) / 2 - 1 - τ
  have hb (j : Fin N) (_ : j ∈ Finset.univ) :
      Complex.cpow (1 + (x j : ℂ) ^ (2 : ℕ)) z =
        Complex.exp ((Real.log (1 + x j ^ (2 : ℕ)) : ℂ) * z) := by
    have hc : (1 + (x j : ℂ) ^ (2 : ℕ)) = ((1 + x j ^ (2 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    change (1 + (x j : ℂ) ^ (2 : ℕ)) ^ z = _
    rw [hc, Complex.ofReal_log (hbody j).le,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hbody j).ne')]
  unfold analyticHuaPickrellWeight
  change (∏ p ∈ pairs N, Complex.cpow (|x p.1 - x p.2| : ℝ) β) *
    (∏ j, Complex.cpow (1 + (x j : ℂ) ^ (2 : ℕ)) z) = _
  rw [Finset.prod_congr rfl hpair, Finset.prod_congr rfl hb, ← Complex.exp_sum, ← Complex.exp_sum,
    ← Complex.exp_add, ← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
  rw [← Real.log_prod (fun p hp' => (hp p hp').ne'), ← Real.log_prod (fun j _ => (hbody j).ne'),
    betaLog_eq hx]
  simp only [tauLog, pairDistanceProduct, oneBodyProduct]
  congr 1
  unfold z
  push_cast
  ring

private def expWeight {N : ℕ} (β τ : ℂ) (x : Tuple N) : ℂ :=
  Complex.exp (β * (betaLog x : ℂ) + (1 + τ) * (tauLog x : ℂ))

/-- The unnormalised finite ordinary trace moment in (18). -/
def analyticHuaPickrellTraceIntegral (N r : ℕ) (β τ : ℂ) : ℂ :=
  ∫ x : Tuple N, (trace x : ℂ) ^ r * analyticHuaPickrellWeight β τ x

private theorem analyticHuaPickrellTraceIntegral_eq (N r : ℕ) (β τ : ℂ) :
    analyticHuaPickrellTraceIntegral N r β τ = ∫ x : Tuple N, (trace x : ℂ) ^ r * expWeight β τ x := by
  apply integral_congr_ae
  filter_upwards [ae_injective_volume N] with x hx
  rw [expWeight, analyticHuaPickrellWeight_eq_exp β τ hx]

private theorem real_exp_tauLog {N : ℕ} (τ : ℝ) (x : Tuple N) :
    Real.exp ((1 + τ) * tauLog x) = huaPickrellWeight 0 (τ : ℂ) x := by
  have he : Real.exp ((1 + τ) * tauLog x) = oneBodyProduct x ^ (-(1 + τ)) := by
    rw [tauLog, Real.rpow_def_of_pos (oneBodyProduct_pos x)]
    congr 1
    ring
  rw [he, oneBodyProduct, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  simp only [huaPickrellWeight, Real.rpow_zero, Finset.prod_const_one, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, zero_div, Real.exp_zero, mul_one, one_mul, sub_zero]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

private theorem integrable_tracePow_expWeight_zero_beta (N r : ℕ) {τ : ℂ} (hτ : (r : ℝ) / 2 - 1 / 2 < τ.re) :
    Integrable (fun x : Tuple N => (trace x : ℂ) ^ r * Complex.exp ((1 + τ) * (tauLog x : ℂ))) volume := by
  have hmeas : AEStronglyMeasurable (fun x : Tuple N => (trace x : ℂ) ^ r *
      Complex.exp ((1 + τ) * (tauLog x : ℂ))) volume :=
    ((Complex.continuous_ofReal.measurable.comp measurable_trace).pow measurable_const |>.mul
      (Complex.continuous_exp.measurable.comp ((measurable_const.add measurable_const).mul
        (Complex.continuous_ofReal.measurable.comp (measurable_tauLog N))))).aestronglyMeasurable
  rw [← integrable_norm_iff hmeas]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, real_exp_tauLog]
  rcases N with _ | N
  · simp only [trace, Finset.univ_eq_empty, Finset.sum_empty,
      huaPickrellWeight, pairs, Finset.filter_empty, Finset.prod_empty, mul_one, abs_zero]
    exact integrable_const _
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hτ0 : -(1 / 2 : ℝ) < (((τ.re : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]
    linarith
  have hrange : (r : ℝ) < 2 * (((τ.re : ℝ) : ℂ)).re + 1 := by
    simp only [Complex.ofReal_re]
    linarith
  have hlow : -1 < (r : ℝ) := by linarith
  simpa only [absPower, Real.rpow_natCast] using
    integrable_huaPickrellWeight_mul_absPower_trace (N := N + 1) (β := 0) (by omega) le_rfl
      hτ0 hlow hrange

private theorem integrable_tracePow_expWeight (N r : ℕ) {β τ : ℂ} (hβ : 0 ≤ β.re)
    (hτ : (r : ℝ) / 2 - 1 / 2 < τ.re) :
    Integrable (fun x : Tuple N => (trace x : ℂ) ^ r * expWeight β τ x) volume := by
  simpa only [expWeight, Complex.exp_add, mul_assoc, mul_comm (Complex.exp (β * _)) (Complex.exp _)] using
    integrable_mul_exp_of_nonpos (integrable_tracePow_expWeight_zero_beta N r hτ)
      (measurable_betaLog N) betaLog_nonpos hβ

theorem integrable_tracePow_analyticHuaPickrellWeight (N r : ℕ) {β τ : ℂ} (hβ : 0 ≤ β.re)
    (hτ : (r : ℝ) / 2 - 1 / 2 < τ.re) :
    Integrable (fun x : Tuple N => (trace x : ℂ) ^ r * analyticHuaPickrellWeight β τ x) volume := by
  apply (integrable_tracePow_expWeight N r hβ hτ).congr
  filter_upwards [ae_injective_volume N] with x hx
  rw [expWeight, analyticHuaPickrellWeight_eq_exp β τ hx]

theorem continuousOn_analyticHuaPickrellTraceIntegral_beta (N r : ℕ) {τ : ℂ}
    (hτ : (r : ℝ) / 2 - 1 / 2 < τ.re) :
    ContinuousOn (fun β : ℂ => analyticHuaPickrellTraceIntegral N r β τ) {β | 0 ≤ β.re} := by
  simp_rw [analyticHuaPickrellTraceIntegral_eq]
  simpa only [expWeight, Complex.exp_add, mul_assoc, mul_comm (Complex.exp (Complex.ofReal _ * _)),
    mul_comm (Complex.exp ((1 + τ) * _))] using
    continuousOn_integral_mul_exp_of_nonpos (integrable_tracePow_expWeight_zero_beta N r hτ)
      (measurable_betaLog N) betaLog_nonpos

theorem differentiableAt_analyticHuaPickrellTraceIntegral_beta (N r : ℕ) {β τ : ℂ} (hβ : 0 < β.re)
    (hτ : (r : ℝ) / 2 - 1 / 2 < τ.re) :
    DifferentiableAt ℂ (fun b : ℂ => analyticHuaPickrellTraceIntegral N r b τ) β := by
  simp_rw [analyticHuaPickrellTraceIntegral_eq]
  simpa only [expWeight, Complex.exp_add, mul_assoc, mul_comm (Complex.exp ((1 + τ) * _))] using
    differentiableAt_integral_mul_exp_of_nonpos (integrable_tracePow_expWeight_zero_beta N r hτ)
      (measurable_betaLog N) betaLog_nonpos hβ

theorem differentiableAt_analyticHuaPickrellTraceIntegral_tau (N r : ℕ) {β τ : ℂ} (hβ : 0 ≤ β.re)
    (hτ : (r : ℝ) / 2 - 1 / 2 < τ.re) :
    DifferentiableAt ℂ (fun w : ℂ => analyticHuaPickrellTraceIntegral N r β w) τ := by
  let a : ℝ := ((r : ℝ) / 2 - 1 / 2 + τ.re) / 2
  have ha : (r : ℝ) / 2 - 1 / 2 < (a : ℂ).re := by
    simp only [Complex.ofReal_re, a]
    linarith
  have hτa : 0 < (τ - (a : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, a]
    linarith
  have h := differentiableAt_integral_mul_exp_of_nonpos (integrable_tracePow_expWeight N r hβ ha)
    (measurable_tauLog N) tauLog_nonpos hτa
  have hcomp := h.comp τ (differentiableAt_id.sub_const (a : ℂ))
  convert hcomp using 1
  funext w
  rw [analyticHuaPickrellTraceIntegral_eq]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [id_eq, expWeight, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The unnormalised moment has a uniform bound on the closed beta half-plane. -/
theorem analyticHuaPickrellTraceIntegral_bounded (N r : ℕ) {τ : ℂ} (hτ : (r : ℝ) / 2 - 1 / 2 < τ.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℂ, 0 ≤ β.re → ‖analyticHuaPickrellTraceIntegral N r β τ‖ ≤ C := by
  let g (x : Tuple N) := (trace x : ℂ) ^ r * Complex.exp ((1 + τ) * (tauLog x : ℂ))
  have hg := integrable_tracePow_expWeight_zero_beta N r hτ
  refine ⟨∫ x : Tuple N, ‖g x‖, integral_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro β hβ
  rw [analyticHuaPickrellTraceIntegral_eq]
  refine (norm_integral_le_integral_norm _).trans <| integral_mono
    (integrable_tracePow_expWeight N r hβ hτ).norm hg.norm fun x => ?_
  have he : ‖Complex.exp (β * (betaLog x : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hβ (betaLog_nonpos x)
  simp only [g, expWeight, Complex.exp_add, norm_mul, norm_pow]
  rw [mul_comm ‖Complex.exp (β * (betaLog x : ℂ))‖, ← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) he

end

end CircJacMoments
