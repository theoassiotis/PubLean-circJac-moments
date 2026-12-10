module

public import CircJacMoments.EnsembleMeasures
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The finite observable in (35). The logarithmic derivative is the negative
sum of reciprocal eigenvalues. Its absolute value is the positive reciprocal
trace, which is the statistic used in Proposition 5.1. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace CircJacMoments

theorem measurableSet_positiveBox (N : ℕ) : MeasurableSet (positiveBox N) := by
  have he : positiveBox N = ⋂ j : Fin N, {x : Tuple N | 0 < x j} := by
    ext x
    simp [positiveBox]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)

theorem measurable_reciprocalTrace (N : ℕ) : Measurable (@reciprocalTrace N) := by
  unfold reciprocalTrace
  exact Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).inv

theorem reciprocalTrace_nonneg {N : ℕ} {x : Tuple N} (hx : x ∈ positiveBox N) :
    0 ≤ reciprocalTrace x := by
  unfold reciprocalTrace
  exact Finset.sum_nonneg fun j _ => (inv_pos.mpr (hx j)).le

theorem reciprocalTrace_pos {N : ℕ} (hN : 0 < N) {x : Tuple N} (hx : x ∈ positiveBox N) :
    0 < reciprocalTrace x := by
  unfold reciprocalTrace
  exact Finset.sum_pos (fun j _ => inv_pos.mpr (hx j)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- The derivative at zero in the Laguerre observable. In a neighbourhood
of zero every factor is nonzero and the logarithm is a sum. -/
theorem hasDerivAt_log_abs_laguerreCharacteristic {N : ℕ} {x : Tuple N}
    (hx : x ∈ positiveBox N) :
    HasDerivAt (fun t => Real.log |laguerreCharacteristic x t|) (-reciprocalTrace x) 0 := by
  have hCoord (j : Fin N) :
      HasDerivAt (fun t : ℝ => Real.log (t - x j)) (-(x j)⁻¹) 0 := by
    have hne : (0 : ℝ) - x j ≠ 0 := sub_ne_zero.mpr (hx j).ne
    simpa only [id_eq, one_div, zero_sub, inv_neg] using
      ((hasDerivAt_id (0 : ℝ)).sub_const (x j)).log hne
  have hSum : HasDerivAt (fun t : ℝ => ∑ j : Fin N, Real.log (t - x j))
      (-reciprocalTrace x) 0 := by
    simpa only [reciprocalTrace, Finset.sum_neg_distrib] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hCoord j)
  apply hSum.congr_of_eventuallyEq
  have hAll : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : Fin N, t < x j :=
    Filter.eventually_all.mpr fun j => eventually_lt_nhds (hx j)
  filter_upwards [hAll] with t ht
  simp only [Real.log_abs, laguerreCharacteristic]
  exact Real.log_prod (fun j _ => sub_ne_zero.mpr (ht j).ne)

theorem deriv_log_abs_laguerreCharacteristic {N : ℕ} {x : Tuple N}
    (hx : x ∈ positiveBox N) :
    deriv (fun t => Real.log |laguerreCharacteristic x t|) 0 = -reciprocalTrace x :=
  (hasDerivAt_log_abs_laguerreCharacteristic hx).deriv

theorem laguerreObservable_eq_reciprocalTrace_rpow {N : ℕ} {x : Tuple N}
    (hx : x ∈ positiveBox N) (r : ℝ) :
    laguerreObservable r x = reciprocalTrace x ^ r := by
  simp only [laguerreObservable, deriv_log_abs_laguerreCharacteristic hx, abs_neg,
    abs_of_nonneg (reciprocalTrace_nonneg hx)]

theorem ae_mem_positiveBox_laguerreLaw (N : ℕ) (β ν : ℝ) :
    ∀ᵐ x ∂(laguerreLaw N β ν), x ∈ positiveBox N := by
  apply Measure.ae_smul_measure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_positiveBox N))

theorem laguerreObservable_ae_eq_reciprocalTrace_rpow (N : ℕ) (β ν r : ℝ) :
    laguerreObservable r =ᵐ[laguerreLaw N β ν] fun x => reciprocalTrace x ^ r :=
  (ae_mem_positiveBox_laguerreLaw N β ν).mono fun _ hx => laguerreObservable_eq_reciprocalTrace_rpow hx r

/-- Equation (35) as a moment of the reciprocal trace. -/
theorem laguerreMoment_eq_integral_reciprocalTrace_rpow (N : ℕ) (β ν r : ℝ) :
    laguerreMoment N β ν r = ∫ x, reciprocalTrace x ^ r ∂laguerreLaw N β ν :=
  integral_congr_ae (laguerreObservable_ae_eq_reciprocalTrace_rpow N β ν r)

theorem laguerreMoment_div_rpow_eq_integral_scaled_reciprocalTrace (N : ℕ) (β ν r : ℝ) :
    laguerreMoment N β ν r / (N : ℝ) ^ r =
      ∫ x, (reciprocalTrace x / (N : ℝ)) ^ r ∂laguerreLaw N β ν := by
  rw [laguerreMoment_eq_integral_reciprocalTrace_rpow, ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_mem_positiveBox_laguerreLaw N β ν] with x hx
  exact (Real.div_rpow (reciprocalTrace_nonneg hx) (Nat.cast_nonneg N) r).symm

end CircJacMoments
