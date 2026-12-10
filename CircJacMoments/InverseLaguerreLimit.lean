module

public import CircJacMoments.HuaPickrellMoments
public import CircJacMoments.FiniteDiagonalReduction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The inverse-Laguerre O–V trace and moment limits in the native scale (2/x). -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace CircJacMoments

noncomputable section

open OrbitalBetaRandomEntire

theorem ae_nativeInverseLaguerre_trace_tendsto (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) :
    ∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray),
      Tendsto (fun N : ℕ => (a.row N).sum / (N : ℝ)) atTop
        (𝓝 (nativeArrayBoundary a).gamma1) :=
  (nativeInverseLaguerre_ae_conditions β hβ ν).mono fun a ha =>
    ((OV.InterlacingArray.normalized_conditions_iff a _).mp ha).2.2.1

theorem ae_nativeInverseLaguerre_row_pos (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) (N : ℕ) :
    ∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray),
      ∀ i, 0 < (a.row N).x i := by
  have hs : MeasurableSet {x : OV.Tuple N | ∀ i, 0 < x.x i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).comp OV.Tuple.measurable_x)
  have hc : MeasurableSet {x : OV.Tuple N | ¬ ∀ i, 0 < x.x i} := hs.compl
  rw [← ae_map_iff (OV.InterlacingArray.measurable_row N).aemeasurable hs]
  change ∀ᵐ x ∂(OV.Orbital.rowLaw (nativeInverseLaguerreArrayLaw β hβ ν) N :
    Measure (OV.Tuple N)), ∀ i, 0 < x.x i
  rw [nativeInverseLaguerreArrayLaw_rowMeasure, ae_iff]
  rw [Measure.smul_apply, OV.Ensembles.ilUnnormalized, withDensity_apply _ hc]
  have hzero : ∫⁻ x in {x : OV.Tuple N | ¬ ∀ i, 0 < x.x i},
      ENNReal.ofReal (OV.Ensembles.ilWeight β ν.value x) ∂OV.Ensembles.chamberVolume N = 0 :=
    (setLIntegral_eq_zero_iff hc (OV.Ensembles.measurable_ilWeight β ν.value N).ennreal_ofReal).2
      (ae_of_all _ fun x hx => by
        rw [OV.Ensembles.ilWeight_eq_zero_of_not_pos β ν.value x hx, ENNReal.ofReal_zero])
  rw [hzero, smul_zero]

def inverseLaguerreTraceLimitLaw (β : ℝ) (hβ : 0 < β) (ν : OV.Ensembles.ILParameter) :
    ProbabilityMeasure ℝ :=
  (nativeInverseLaguerreArrayLaw β hβ ν).map (fun a => (nativeArrayBoundary a).gamma1)

theorem ae_inverseLaguerreTraceLimitLaw_nonneg (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) :
    ∀ᵐ x ∂(inverseLaguerreTraceLimitLaw β hβ ν : Measure ℝ), 0 ≤ x := by
  have hX : Measurable (fun a => (nativeArrayBoundary a).gamma1) :=
    OV.Parameters.continuous_gamma1.measurable.comp measurable_nativeArrayBoundary
  have hs : MeasurableSet {x : ℝ | 0 ≤ x} := measurableSet_Ici
  change ∀ᵐ x ∂Measure.map (fun a => (nativeArrayBoundary a).gamma1)
    (nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray), 0 ≤ x
  rw [ae_map_iff hX.aemeasurable hs]
  filter_upwards [(ae_all_iff.mpr (ae_nativeInverseLaguerre_row_pos β hβ ν)),
    ae_nativeInverseLaguerre_trace_tendsto β hβ ν] with a hpos ha
  apply ge_of_tendsto' ha
  intro N
  exact div_nonneg (Finset.sum_nonneg (fun i _ => (hpos N i).le)) (by positivity)

theorem integrable_nativeInverseLaguerre_rank_one (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) {r : ℝ} (hr : r < ν.value + 1) :
    Integrable (fun a => absPower r (a.row 1).sum)
      (nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray) := by
  let f (x : OV.Tuple 1) := absPower r x.sum
  change Integrable (f ∘ fun a : OV.InterlacingArray => a.row 1)
    (nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray)
  refine Integrable.comp_aemeasurable ?_ (OV.InterlacingArray.measurable_row 1).aemeasurable
  change Integrable f (OV.Orbital.rowLaw (nativeInverseLaguerreArrayLaw β hβ ν) 1 : Measure _)
  rw [nativeInverseLaguerreArrayLaw_rowMeasure]
  apply Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr
    (OV.Ensembles.ilUnnormalized_positive β ν.value 1).ne')
  rw [OV.Ensembles.ilUnnormalized,
    integrable_withDensity_iff_integrable_smul₀'
      (OV.Ensembles.measurable_ilWeight β ν.value 1).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  let ν' : OV.Ensembles.ILParameter := ⟨ν.value - r, by linarith⟩
  convert OV.Ensembles.integrable_ilWeight β hβ.le ν' 1 Nat.one_pos using 1
  funext x
  simp only [ENNReal.toReal_ofReal (OV.Ensembles.ilWeight_nonneg β ν.value x), smul_eq_mul]
  by_cases hx : ∀ i, 0 < x.x i
  · rw [OV.Ensembles.ilWeight, ite_eq_left hx, OV.Ensembles.ilWeight, ite_eq_left hx]
    simp only [f, absPower, OV.Tuple.sum, Fin.sum_univ_one, abs_of_pos (hx 0), Nat.cast_one,
      sub_self, mul_zero, sub_zero, ν', Fin.prod_univ_one]
    calc
      _ = (x.x 0 ^ (-ν.value - 2) * x.x 0 ^ r) *
          (Real.exp (-2 / x.x 0) * OV.Ensembles.vandermondePower β x.x) := by ring
      _ = _ := by
        rw [← Real.rpow_add (hx 0), show -ν.value - 2 + r = -(ν.value - r) - 2 by ring]
        ring
  · rw [OV.Ensembles.ilWeight_eq_zero_of_not_pos β ν.value x hx,
      OV.Ensembles.ilWeight_eq_zero_of_not_pos β ν'.value x hx, zero_mul]

/-- Weak convergence of inverse-Laguerre traces before the scale change from (2/x) to (1/x). -/
theorem inverseLaguerreTraceLimitLaw_tendsto (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ a : OV.InterlacingArray, g ((a.row N).sum / (N : ℝ))
        ∂(nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray)) atTop
      (𝓝 (∫ x, g x ∂(inverseLaguerreTraceLimitLaw β hβ ν : Measure ℝ))) := by
  change Tendsto _ atTop (𝓝 (∫ x, g x ∂Measure.map (fun a => (nativeArrayBoundary a).gamma1)
    (nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray)))
  have hX : Measurable (fun a => (nativeArrayBoundary a).gamma1) :=
    OV.Parameters.continuous_gamma1.measurable.comp measurable_nativeArrayBoundary
  rw [integral_map hX.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall fun n =>
      (g.continuous.measurable.comp ((measurable_nativeRowSum.comp
        (OV.InterlacingArray.measurable_row n)).div_const (n : ℝ))).aestronglyMeasurable
  · exact ⟨‖g‖, Filter.Eventually.of_forall fun n =>
      ae_of_all _ fun a => BoundedContinuousFunction.norm_coe_le_norm g _⟩
  · filter_upwards [ae_nativeInverseLaguerre_trace_tendsto β hβ ν] with a ha
    exact (g.continuous.continuousAt.tendsto.comp ha)

/-- The inverse-Laguerre diagonal averages form the same backward martingale as
in Section 3. The admissible rank-one moments extend through (p<ν+1). -/
theorem inverseLaguerreTraceLimitLaw_moments_tendsto (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) (hν : 0 < ν.value)
    {p : ℝ} (hp : 0 ≤ p) (hpt : p < ν.value + 1) :
    Integrable (fun x : ℝ => x ^ p) (inverseLaguerreTraceLimitLaw β hβ ν : Measure ℝ) ∧
      Tendsto (fun N : ℕ => ∫ a : OV.InterlacingArray, ((a.row N).sum / (N : ℝ)) ^ p
        ∂(nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray)) atTop
      (𝓝 (∫ x : ℝ, x ^ p ∂(inverseLaguerreTraceLimitLaw β hβ ν : Measure ℝ))) := by
  let M := nativeInverseLaguerreArrayLaw β hβ ν
  let X (a : OV.InterlacingArray) := (nativeArrayBoundary a).gamma1
  have hX : Measurable X :=
    OV.Parameters.continuous_gamma1.measurable.comp measurable_nativeArrayBoundary
  have hL : ∀ᵐ a ∂(M : Measure OV.InterlacingArray),
      Tendsto (fun n => diagonalAverage n (nativeDiagonalSequence a)) atTop (𝓝 (X a)) := by
    filter_upwards [ae_nativeInverseLaguerre_trace_tendsto β hβ ν] with a ha
    simpa only [Function.comp_def, nativeDiagonalAverage_eq] using ha.comp (tendsto_add_atTop_nat 1)
  let r : ℝ := max 1 p
  have hr : 1 ≤ r := le_max_left _ _
  have hpr : p ≤ r := le_max_right _ _
  have hrt : r < ν.value + 1 := max_lt (by linarith) hpt
  obtain ⟨hInt, hTendsto⟩ := diagonalProcess_moments_tendsto
    (μ := (M : Measure OV.InterlacingArray)) measurable_nativeDiagonalSequence hL
    (nativeCoherent_diagonalLaw_swap (ensembleTheta β hβ) M
      (nativeInverseLaguerreArrayLaw_coherent β hβ ν)) hr hp hpr
    (by simpa only [nativeDiagonalSequence_zero] using
      integrable_nativeInverseLaguerre_rank_one β hβ ν hrt)
  have hPower : Measurable (absPower p) := by unfold absPower; fun_prop
  have hlim : Integrable (absPower p) (inverseLaguerreTraceLimitLaw β hβ ν : Measure ℝ) :=
    (integrable_map_measure hPower.aestronglyMeasurable hX.aemeasurable).2 hInt
  have heq : absPower p =ᵐ[(inverseLaguerreTraceLimitLaw β hβ ν : Measure ℝ)]
      fun x => x ^ p :=
    (ae_inverseLaguerreTraceLimitLaw_nonneg β hβ ν).mono fun x hx => by
      simp only [absPower, abs_of_nonneg hx]
  refine ⟨hlim.congr heq, ?_⟩
  rw [← integral_congr_ae heq]
  change Tendsto _ atTop (𝓝 (∫ x, absPower p x ∂Measure.map X (M : Measure OV.InterlacingArray)))
  rw [integral_map hX.aemeasurable hPower.aestronglyMeasurable]
  have hN (N : ℕ) :
      (∫ a : OV.InterlacingArray, absPower p ((a.row N).sum / (N : ℝ))
        ∂(M : Measure OV.InterlacingArray)) =
      ∫ a : OV.InterlacingArray, ((a.row N).sum / (N : ℝ)) ^ p
        ∂(M : Measure OV.InterlacingArray) := by
    apply integral_congr_ae
    filter_upwards [ae_nativeInverseLaguerre_row_pos β hβ ν N] with a ha
    have hs : 0 ≤ (a.row N).sum := Finset.sum_nonneg fun i _ => (ha i).le
    simp only [absPower, abs_of_nonneg (div_nonneg hs (Nat.cast_nonneg N))]
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [nativeDiagonalAverage_eq, hN] using hTendsto

/-- Proposition 3.9 applied to inverse-Laguerre rows. The rank-zero term
accounts for the zeroth power. -/
theorem integral_inverseLaguerreTraceLimitLaw_pow_eq_finiteMoments (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) (r : ℕ) (hr : (r : ℝ) < ν.value + 1) :
    Integrable (fun x : ℝ => x ^ r) (inverseLaguerreTraceLimitLaw β hβ ν : Measure ℝ) ∧
      (∫ x, x ^ r ∂(inverseLaguerreTraceLimitLaw β hβ ν : Measure ℝ)) =
        (1 / (r.factorial : ℝ)) * ∑ k ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ (r - k) * (r.choose k : ℝ) *
            ∫ a, (a.row k).sum ^ r
              ∂(nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray) := by
  let M := nativeInverseLaguerreArrayLaw β hβ ν
  let X (a : OV.InterlacingArray) := (nativeArrayBoundary a).gamma1
  have hX : Measurable X :=
    OV.Parameters.continuous_gamma1.measurable.comp measurable_nativeArrayBoundary
  have hPow : Measurable (fun x : ℝ => x ^ r) := measurable_id.pow_const r
  have hFirst : Integrable (fun a => |(a.row 1).sum| ^ r) (M : Measure OV.InterlacingArray) := by
    simpa only [absPower, Real.rpow_natCast] using integrable_nativeInverseLaguerre_rank_one β hβ ν hr
  obtain ⟨hi, heq⟩ := native_gamma1_pow_eq_rowSum_moments (ensembleTheta β hβ) M
    (nativeInverseLaguerreArrayLaw_coherent β hβ ν) r hFirst
  change Integrable (fun x : ℝ => x ^ r) (Measure.map X (M : Measure OV.InterlacingArray)) ∧
    (∫ x, x ^ r ∂Measure.map X (M : Measure OV.InterlacingArray)) = _
  exact ⟨(integrable_map_measure hPow.aestronglyMeasurable hX.aemeasurable).2 hi,
    (integral_map hX.aemeasurable hPow.aestronglyMeasurable).trans heq⟩

end
end CircJacMoments
