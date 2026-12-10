module

public import CircJacMoments.NormalizationLimit
public import CircJacMoments.TraceReflection

/-! Assembly of the convergence statement in Theorem 1.1 from the Section 2
normalisation and Section 3 trace limits. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CircJacMoments

/-- The weak trace limits also give reflection symmetry for real parameters.
The trace moment input is required only on the positive real-part domain. -/
theorem theorem1_1Convergence_of_traceLimits (hnorm : Proposition2_3)
    (htrace : ∀ β : ℝ, 0 < β → ∃ X : ℂ → ProbabilityMeasure ℝ,
      (∀ τ : ℂ, -(1 / 2 : ℝ) < τ.re → IsHuaPickrellLimit β τ (X τ)) ∧
      ∀ (τ : ℂ) (p : ℝ), 0 < τ.re → 0 ≤ p → p < 2 * τ.re + 1 →
        Integrable (absPower p) (X τ : Measure ℝ) ∧
        Tendsto (fun N : ℕ => ∫ x, absPower p (trace x / (N : ℝ)) ∂huaPickrellLaw N β τ)
          atTop (𝓝 (∫ x, absPower p x ∂(X τ : Measure ℝ)))) : Theorem1_1Convergence := by
  intro β hβ
  obtain ⟨X, hweak, hmoments⟩ := htrace β hβ
  refine ⟨X, hweak, ?_, ?_⟩
  · intro τ hτ
    exact map_neg_of_IsHuaPickrellLimit β τ (X τ) (hweak τ (by simpa using hτ))
  · intro s h δ hδ hs hτ hh hhτ
    have hτ' : 0 < ((s : ℂ) + δ).re := by simpa using hτ
    have hhτ' : 2 * h < 2 * ((s : ℂ) + δ).re + 1 := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    obtain ⟨hint, hmoment⟩ := hmoments ((s : ℂ) + δ) (2 * h) hτ' (by positivity) hhτ'
    have hnorm' := (hnorm β δ s hβ hδ hs (by linarith)).2
    exact ⟨hint, tendsto_normalizedJointMoment_of_limits hβ δ s h
      (by linarith) (by linarith) (by linarith) hhτ _ hnorm' hmoment⟩

end CircJacMoments
