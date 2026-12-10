module

public import CircJacMoments.LaguerreObservable
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The pointwise limit and domination used in the Jacobi-to-Laguerre
limit from (39) to (40), along positive integer Jacobi parameters. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CircJacMoments

noncomputable section

def scaledJacobiCutoff (m : ℕ) : ℝ → ℝ :=
  (Ioc 0 (m : ℝ)).indicator fun x => (1 - x / (m : ℝ)) ^ m

theorem tendsto_scaledJacobiCutoff {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m => scaledJacobiCutoff m x) atTop (𝓝 (Real.exp (-x))) := by
  have ht : Tendsto (fun m : ℕ => (1 - x / (m : ℝ)) ^ m) atTop (𝓝 (Real.exp (-x))) := by
    simpa only [neg_div, sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-x)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with m hm
  rw [Nat.ceil_le] at hm
  have hx' : x ∈ Ioc (0 : ℝ) (m : ℝ) := ⟨hx, hm⟩
  rw [scaledJacobiCutoff, indicator_of_mem hx']

theorem scaledJacobiCutoff_bounds (m : ℕ) (x : ℝ) :
    0 ≤ scaledJacobiCutoff m x ∧ scaledJacobiCutoff m x ≤ Real.exp (-x) := by
  by_cases h : x ∈ Ioc (0 : ℝ) (m : ℝ)
  · have hm : 0 < (m : ℝ) := h.1.trans_le h.2
    have hb : 0 ≤ 1 - x / (m : ℝ) :=
      sub_nonneg.mpr ((div_le_one hm).mpr h.2)
    rw [scaledJacobiCutoff, indicator_of_mem h]
    refine ⟨pow_nonneg hb _, ?_⟩
    calc
      _ ≤ Real.exp (-(x / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ hb (Real.one_sub_le_exp_neg _) _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
  · rw [scaledJacobiCutoff, indicator_of_notMem h]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

/-- Dominated convergence for the coordinate factors of (39). The
Vandermonde, monomial powers and moment insertion enter as the fixed multiplier. -/
theorem tendsto_integral_scaledJacobiCutoff {N : ℕ} {f : Tuple N → ℝ}
    (hf : Measurable f)
    (hi : IntegrableOn (fun x : Tuple N => f x * ∏ j, Real.exp (-x j)) (positiveBox N)) :
    Tendsto (fun m : ℕ => ∫ x in positiveBox N, f x * ∏ j, scaledJacobiCutoff m (x j))
      atTop (𝓝 (∫ x in positiveBox N, f x * ∏ j, Real.exp (-x j))) := by
  apply tendsto_integral_of_dominated_convergence (fun x : Tuple N => ‖f x * ∏ j, Real.exp (-x j)‖)
  · intro m
    apply (hf.mul (Finset.measurable_prod _ fun j _ => ?_)).aestronglyMeasurable
    exact ((show Measurable fun y : ℝ => (1 - y / (m : ℝ)) ^ m by fun_prop).indicator
      measurableSet_Ioc).comp (measurable_pi_apply j)
  · exact hi.norm
  · intro m
    apply ae_of_all
    intro x
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (scaledJacobiCutoff_bounds m (x j)).1),
      abs_of_nonneg (Finset.prod_nonneg fun j _ => (Real.exp_pos (-x j)).le)]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun j _ => (scaledJacobiCutoff_bounds m (x j)).1)
        (fun j _ => (scaledJacobiCutoff_bounds m (x j)).2)) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
    exact (tendsto_finsetProd Finset.univ fun j _ => tendsto_scaledJacobiCutoff (hx j)).const_mul (f x)

end
end CircJacMoments
