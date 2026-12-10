module

public import CircJacMoments.BackwardAverages
public import CircJacMoments.BackwardMomentLimit
public import CircJacMoments.Ensembles

/-! The moment step in Proposition 3.8, on the exchangeable diagonal law,
and uniqueness of the weak trace-limit description. -/

@[expose] public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

namespace CircJacMoments

/-- Once the trace averages have an almost-sure limit as in Proposition 3.7,
the backward conditional expectations give all absolute moments through the
rank-one integrability exponent. -/
theorem diagonalAverage_moments_tendsto {μ : Measure (ℕ → ℝ)} [IsFiniteMeasure μ]
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) μ = μ)
    {L : (ℕ → ℝ) → ℝ} (hL : ∀ᵐ x ∂μ,
      Tendsto (fun n => diagonalAverage n x) atTop (𝓝 (L x)))
    {r t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r)
    (hrankOne : Integrable (fun x : ℕ → ℝ => absPower r (x 0)) μ) :
    Integrable (fun x => absPower t (L x)) μ ∧
      Tendsto (fun n => ∫ x, absPower t (diagonalAverage n x) ∂μ)
        atTop (𝓝 (∫ x, absPower t (L x) ∂μ)) := by
  have h0 : Integrable (fun x : ℕ → ℝ => x 0) μ :=
    integrable_of_integrable_absPower hr (measurable_pi_apply 0).aestronglyMeasurable hrankOne
  exact absPower_moments_tendsto_of_ae_eq_condExp diagonalAverageTail diagonalAverageTail_le
    hr ht htr hrankOne (diagonalAverage_ae_eq_condExp hswap h0) hL

/-- The L^r convergence of the backward averages in the proof of Proposition 3.8. -/
theorem diagonalAverage_Lr_tendsto {μ : Measure (ℕ → ℝ)} [IsFiniteMeasure μ]
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) μ = μ)
    {L : (ℕ → ℝ) → ℝ} (hL : ∀ᵐ x ∂μ,
      Tendsto (fun n => diagonalAverage n x) atTop (𝓝 (L x)))
    {r : ℝ} (hr : 1 ≤ r)
    (hrankOne : Integrable (fun x : ℕ → ℝ => absPower r (x 0)) μ) :
    Tendsto (fun n => ∫ x, absPower r (diagonalAverage n x - L x) ∂μ) atTop (𝓝 0) := by
  have h0 : Integrable (fun x : ℕ → ℝ => x 0) μ :=
    integrable_of_integrable_absPower hr (measurable_pi_apply 0).aestronglyMeasurable hrankOne
  exact absPower_sub_tendsto_zero_of_ae_eq_condExp diagonalAverageTail diagonalAverageTail_le
    hr hrankOne (diagonalAverage_ae_eq_condExp hswap h0) hL

theorem isTraceLimitLaw_unique {rowLaw : (N : ℕ) → Measure (Tuple N)}
    {rowTrace : {N : ℕ} → Tuple N → ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hμ : IsTraceLimitLaw rowLaw rowTrace μ) (hν : IsTraceLimitLaw rowLaw rowTrace ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure
    (fun f => tendsto_nhds_unique (hμ f) (hν f))

end CircJacMoments
