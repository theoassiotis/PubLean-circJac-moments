module

public import CircJacMoments.InverseLaguerreLimit
public import CircJacMoments.LaguerreObservable

/-! The scale change in Section 5 from native inverse-Laguerre rows to the
reciprocal trace of the labelled Laguerre ensemble. -/

@[expose] public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

namespace CircJacMoments

noncomputable section

open OrbitalBetaRandomEntire

/-- The finite trace law identity under the reciprocal transformation of (35). -/
def LaguerreReciprocalTraceTransport : Prop :=
  ∀ (N : ℕ) (β : ℝ) (hβ : 0 < β) (ν : OV.Ensembles.ILParameter),
    Measure.map reciprocalTrace (laguerreLaw N β ν.value) =
      Measure.map (fun a : OV.InterlacingArray => (a.row N).sum / 2)
        (nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray)

def laguerreTraceLimitLaw (β : ℝ) (hβ : 0 < β) (ν : OV.Ensembles.ILParameter) :
    ProbabilityMeasure ℝ :=
  (inverseLaguerreTraceLimitLaw β hβ ν).map (fun x => x / 2)

theorem ae_laguerreTraceLimitLaw_nonneg (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) :
    ∀ᵐ x ∂(laguerreTraceLimitLaw β hβ ν : Measure ℝ), 0 ≤ x := by
  have hs : MeasurableSet {x : ℝ | 0 ≤ x} := measurableSet_Ici
  have hd : Measurable (fun x : ℝ => x / 2) := measurable_id.div_const _
  rw [laguerreTraceLimitLaw, ProbabilityMeasure.toMeasure_map, ae_map_iff hd.aemeasurable hs]
  exact (ae_inverseLaguerreTraceLimitLaw_nonneg β hβ ν).mono fun x hx => div_nonneg hx (by norm_num)

private theorem integral_laguerre_averagedTrace_eq_native (ht : LaguerreReciprocalTraceTransport)
    (N : ℕ) (β : ℝ) (hβ : 0 < β) (ν : OV.Ensembles.ILParameter)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (reciprocalTrace x / (N : ℝ)) ∂laguerreLaw N β ν.value) =
      ∫ a : OV.InterlacingArray, g (((a.row N).sum / (N : ℝ)) / 2)
        ∂(nativeInverseLaguerreArrayLaw β hβ ν : Measure OV.InterlacingArray) := by
  let f (t : ℝ) := g (t / (N : ℝ))
  have hf : Measurable f := hg.comp (measurable_id.div_const _)
  have ha : Measurable (fun a : OV.InterlacingArray => (a.row N).sum / 2) :=
    (measurable_nativeRowSum.comp (OV.InterlacingArray.measurable_row N)).div_const _
  have h := congrArg (fun μ : Measure ℝ => ∫ x, f x ∂μ) (ht N β hβ ν)
  rw [integral_map (measurable_reciprocalTrace N).aemeasurable hf.aestronglyMeasurable,
    integral_map ha.aemeasurable hf.aestronglyMeasurable] at h
  simpa only [f, div_div, mul_comm (2 : ℝ)] using h

theorem isLaguerreLimit_laguerreTraceLimitLaw (ht : LaguerreReciprocalTraceTransport)
    (β : ℝ) (hβ : 0 < β) (ν : OV.Ensembles.ILParameter) :
    IsLaguerreLimit β ν.value (laguerreTraceLimitLaw β hβ ν) := by
  intro g
  let d : C(ℝ, ℝ) := ⟨fun x => x / 2, continuous_id.div_const _⟩
  have hd : Measurable (fun x : ℝ => x / 2) := d.continuous.measurable
  simp_rw [integral_laguerre_averagedTrace_eq_native ht _ β hβ ν g.continuous.measurable]
  rw [laguerreTraceLimitLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hd.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  exact inverseLaguerreTraceLimitLaw_tendsto β hβ ν (g.compContinuous d)

/-- The convergence clause of Proposition 5.1, given the finite reciprocal trace transport. -/
theorem laguerreTraceLimitLaw_moments_tendsto (ht : LaguerreReciprocalTraceTransport)
    (β : ℝ) (hβ : 0 < β) (ν : OV.Ensembles.ILParameter) (hν : 0 < ν.value)
    {p : ℝ} (hp : 0 ≤ p) (hpt : p < ν.value + 1) :
    Integrable (fun x : ℝ => x ^ p) (laguerreTraceLimitLaw β hβ ν : Measure ℝ) ∧
      Tendsto (fun N : ℕ => laguerreMoment N β ν.value p / (N : ℝ) ^ p)
        atTop (𝓝 (∫ x : ℝ, x ^ p ∂(laguerreTraceLimitLaw β hβ ν : Measure ℝ))) := by
  let M := nativeInverseLaguerreArrayLaw β hβ ν
  let V := inverseLaguerreTraceLimitLaw β hβ ν
  have hd : Measurable (fun x : ℝ => x / 2) := measurable_id.div_const _
  have hpmeas : Measurable (fun x : ℝ => x ^ p) := by fun_prop
  obtain ⟨hi, hlim⟩ := inverseLaguerreTraceLimitLaw_moments_tendsto β hβ ν hν hp hpt
  have hV : (fun x : ℝ => x ^ p / (2 : ℝ) ^ p) =ᵐ[(V : Measure ℝ)]
      fun x => (x / 2) ^ p :=
    (ae_inverseLaguerreTraceLimitLaw_nonneg β hβ ν).mono fun x hx =>
      (Real.div_rpow hx (by norm_num) p).symm
  have hI : Integrable (fun x : ℝ => (x / 2) ^ p) (V : Measure ℝ) :=
    (hi.div_const _).congr hV
  rw [laguerreTraceLimitLaw, ProbabilityMeasure.toMeasure_map]
  refine ⟨(integrable_map_measure hpmeas.aestronglyMeasurable hd.aemeasurable).2 hI, ?_⟩
  rw [integral_map hd.aemeasurable hpmeas.aestronglyMeasurable,
    ← integral_congr_ae hV, integral_div]
  simp_rw [laguerreMoment_div_rpow_eq_integral_scaled_reciprocalTrace,
    integral_laguerre_averagedTrace_eq_native ht _ β hβ ν hpmeas]
  have hN (N : ℕ) :
      (∫ a : OV.InterlacingArray, (((a.row N).sum / (N : ℝ)) / 2) ^ p ∂(M : Measure OV.InterlacingArray)) =
      (∫ a : OV.InterlacingArray, ((a.row N).sum / (N : ℝ)) ^ p ∂(M : Measure OV.InterlacingArray)) /
        (2 : ℝ) ^ p := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_nativeInverseLaguerre_row_pos β hβ ν N] with a ha
    have hs : 0 ≤ (a.row N).sum := Finset.sum_nonneg fun i _ => (ha i).le
    exact Real.div_rpow (div_nonneg hs (Nat.cast_nonneg N)) (by norm_num) p
  change Tendsto (fun N => ∫ a : OV.InterlacingArray,
    (((a.row N).sum / (N : ℝ)) / 2) ^ p ∂(M : Measure OV.InterlacingArray)) atTop _
  simp_rw [hN]
  exact hlim.div_const _

end
end CircJacMoments
