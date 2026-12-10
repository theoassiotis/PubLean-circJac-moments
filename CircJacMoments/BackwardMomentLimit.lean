module

public import CircJacMoments.Ensembles
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! Moment convergence for the backward conditional averages of Proposition 3.8.
The almost-sure limit is supplied by Proposition 3.7. Conditional Jensen
and uniform integrability yield convergence through the endpoint exponent. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace CircJacMoments

private theorem absPower_le_one_add_absPower {r t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (x : ℝ) : absPower t x ≤ 1 + absPower r x := by
  have h0 : 0 ≤ absPower r x := Real.rpow_nonneg (abs_nonneg x) _
  by_cases hx : 1 ≤ |x|
  · exact (Real.rpow_le_rpow_of_exponent_le hx htr).trans (le_add_of_nonneg_left zero_le_one)
  · have h : absPower t x ≤ 1 := by
      simpa only [absPower, Real.one_rpow] using
        Real.rpow_le_rpow (abs_nonneg x) (le_of_not_ge hx) ht
    exact h.trans (le_add_of_nonneg_right h0)

/-- An integrable absolute moment of order at least one gives integrability. -/
theorem integrable_of_integrable_absPower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hX : AEStronglyMeasurable X μ) (hXr : Integrable (fun ω => absPower r (X ω)) μ) :
    Integrable X μ := by
  have hmajor : Integrable (fun ω => 1 + absPower r (X ω)) μ :=
    (integrable_const (1 : ℝ)).add hXr
  refine hmajor.mono' hX (ae_of_all _ fun ω => ?_)
  simpa only [absPower, Real.rpow_one, Real.norm_eq_abs] using
    absPower_le_one_add_absPower zero_le_one hr (X ω)

private theorem uniformIntegrable_absPower_of_ae_eq_condExp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω))
    {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} {r t : ℝ}
    (hr : 1 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r)
    (hXr : Integrable (fun ω => absPower r (X ω)) μ)
    (hY : ∀ n, Y n =ᵐ[μ] μ[X | m n]) :
    UniformIntegrable (fun n ω => absPower t (Y n ω)) 1 μ := by
  let F (n : ℕ) (ω : Ω) := absPower t (Y n ω)
  let G (n : ℕ) := μ[(fun ω => 1 + absPower r (X ω)) | m n]
  have hc : Continuous (absPower t) := (Real.continuous_rpow_const ht).comp continuous_abs
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hE : Integrable (μ[X | m n]) μ := integrable_condExp
    exact hc.comp_aestronglyMeasurable (hE.aestronglyMeasurable.congr (hY n).symm)
  have hsource : Integrable (fun ω => 1 + absPower r (X ω)) μ :=
    (integrable_const (1 : ℝ)).add hXr
  have hG : UniformIntegrable G 1 μ := hsource.uniformIntegrable_condExp hm
  have hXnorm : Integrable (fun ω => ‖X ω‖ ^ r) μ := by
    simpa only [absPower, Real.norm_eq_abs] using hXr
  have hJ (n : ℕ) : (fun ω => absPower r (μ[X | m n] ω)) ≤ᵐ[μ]
      μ[(fun ω => absPower r (X ω)) | m n] := by
    simpa only [absPower, Real.norm_eq_abs] using
      Integrable.norm_condExp_rpow_le (m := m n) hr hXnorm
  have hG_add (n : ℕ) : G n =ᵐ[μ] (fun ω => 1 + μ[(fun x => absPower r (X x)) | m n] ω) := by
    have h := condExp_add (integrable_const (μ := μ) (1 : ℝ)) hXr (m n)
    rw [condExp_const (hm n) (1 : ℝ)] at h
    exact h
  have hdom (n : ℕ) : (‖F n ·‖ₑ) ≤ᵐ[μ] (‖G n ·‖ₑ) := by
    filter_upwards [hY n, hJ n, hG_add n] with ω hEq hJω hGω
    have h0 : 0 ≤ F n ω := Real.rpow_nonneg (abs_nonneg _) _
    have hle : F n ω ≤ G n ω := calc
      _ ≤ 1 + absPower r (Y n ω) := absPower_le_one_add_absPower ht htr _
      _ ≤ _ := by
        rw [hGω, hEq]
        exact add_le_add_right hJω 1
    rw [Real.enorm_of_nonneg h0, Real.enorm_of_nonneg (h0.trans hle)]
    exact ENNReal.ofReal_le_ofReal hle
  refine ⟨hG.unifIntegrable.ae_mono hF_meas hdom, ?_⟩
  obtain ⟨C, hC⟩ := hG.2
  exact ⟨C, fun n => (eLpNorm_mono_enorm_ae (hF_meas n) (hdom n)).trans (hC n)⟩

/-- If the conditional averages have an almost-sure limit, every absolute
moment through the integrable moment of the original variable converges. -/
theorem absPower_moments_tendsto_of_ae_eq_condExp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω))
    {X L : Ω → ℝ} {Y : ℕ → Ω → ℝ} {r t : ℝ}
    (hr : 1 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r)
    (hXr : Integrable (fun ω => absPower r (X ω)) μ)
    (hY : ∀ n, Y n =ᵐ[μ] μ[X | m n])
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (L ω))) :
    Integrable (fun ω => absPower t (L ω)) μ ∧
      Tendsto (fun n => ∫ ω, absPower t (Y n ω) ∂μ) atTop
        (𝓝 (∫ ω, absPower t (L ω) ∂μ)) := by
  let F (n : ℕ) (ω : Ω) := absPower t (Y n ω)
  have hc : Continuous (absPower t) := (Real.continuous_rpow_const ht).comp continuous_abs
  have hF : UniformIntegrable F 1 μ :=
    uniformIntegrable_absPower_of_ae_eq_condExp m hm hr ht htr hXr hY
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (absPower t (L ω))) :=
    hL.mono fun ω hω => (hc.tendsto (L ω)).comp hω
  have hInt := hF.integrable_of_ae_tendsto hlim
  have hLp := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hF.aestronglyMeasurable
    (memLp_one_iff_integrable.mpr hInt) hF.unifIntegrable hlim
  exact ⟨hInt, tendsto_integral_of_L1' _
    (Eventually.of_forall fun n => memLp_one_iff_integrable.mp (hF.memLp n)) hLp⟩

/-- The conditional averages converge to their almost-sure limit in `L^r`,
as used in the proof of Proposition 3.8. -/
theorem absPower_sub_tendsto_zero_of_ae_eq_condExp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω))
    {X L : Ω → ℝ} {Y : ℕ → Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hXr : Integrable (fun ω => absPower r (X ω)) μ)
    (hY : ∀ n, Y n =ᵐ[μ] μ[X | m n])
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (L ω))) :
    Tendsto (fun n => ∫ ω, absPower r (Y n ω - L ω) ∂μ) atTop (𝓝 0) := by
  let p := ENNReal.ofReal r
  have hr_pos := zero_lt_one.trans_le hr
  have hp_one : 1 ≤ p := by
    simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp_one).ne'
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_real : p.toReal = r := ENNReal.toReal_ofReal hr_pos.le
  have hY_meas (n : ℕ) : AEStronglyMeasurable (Y n) μ := by
    have hE : Integrable (μ[X | m n]) μ := integrable_condExp
    exact hE.aestronglyMeasurable.congr (hY n).symm
  have hL_meas := aestronglyMeasurable_of_tendsto_ae atTop hY_meas hL
  have hUI := uniformIntegrable_absPower_of_ae_eq_condExp m hm hr hr_pos.le le_rfl hXr hY
  have hnorm {ν : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f ν) :
      eLpNorm (fun ω => absPower r (f ω)) 1 ν = eLpNorm f p ν ^ r := by
    simpa only [absPower, Real.norm_eq_abs, one_mul] using
      eLpNorm_norm_rpow (p := 1) f hf hr_pos
  have hUI_Y : UnifIntegrable Y p μ := by
    rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := unifIntegrable_iff.mp hUI.unifIntegrable (ε ^ r)
      (ENNReal.rpow_pos_of_nonneg hε hr_pos.le)
    refine ⟨δ, hδ_pos, fun n s hs => (ENNReal.rpow_le_rpow_iff hr_pos).mp ?_⟩
    rw [← hnorm (hY_meas n).restrict]
    exact hδ n s hs
  have hc : Continuous (absPower r) := (Real.continuous_rpow_const hr_pos.le).comp continuous_abs
  have hLmom : Integrable (fun ω => absPower r (L ω)) μ :=
    hUI.integrable_of_ae_tendsto (hL.mono fun ω hω => (hc.tendsto (L ω)).comp hω)
  have hMemLp {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
      (hf_int : Integrable (fun ω => absPower r (f ω)) μ) : MemLp f p μ := by
    apply (integrable_norm_rpow_iff hf hp0 hp_top).mp
    simpa only [hp_real, absPower, Real.norm_eq_abs] using hf_int
  have hL_mem := hMemLp hL_meas hLmom
  have hY_mem (n : ℕ) := hMemLp (hY_meas n) (memLp_one_iff_integrable.mp (hUI.memLp n))
  have hLp := tendsto_Lp_finite_of_tendsto_ae hp_one hp_top hY_meas hL_mem hUI_Y hL
  have hLp_pow := ((ENNReal.continuous_rpow_const (y := r)).tendsto (0 : ℝ≥0∞)).comp hLp
  rw [ENNReal.zero_rpow_of_pos hr_pos] at hLp_pow
  have hL1 : Tendsto (fun n => eLpNorm (fun ω => absPower r (Y n ω - L ω)) 1 μ)
      atTop (𝓝 0) :=
    hLp_pow.congr fun n => (hnorm ((hY_meas n).sub hL_meas)).symm
  have hInt (n : ℕ) : Integrable (fun ω => absPower r (Y n ω - L ω)) μ := by
    simpa only [hp_real, absPower, Real.norm_eq_abs, Pi.sub_apply] using
      (integrable_norm_rpow_iff ((hY_meas n).sub hL_meas) hp0 hp_top).mpr ((hY_mem n).sub hL_mem)
  simpa only [Pi.zero_apply, integral_zero] using
    tendsto_integral_of_L1' (0 : Ω → ℝ) (Eventually.of_forall hInt) (by simpa only [sub_zero] using hL1)

end CircJacMoments
