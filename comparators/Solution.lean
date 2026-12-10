module

public import CircJacMoments

                                                                                

public section

open Filter MeasureTheory CircJacMoments
open scoped BigOperators Topology

namespace CircJacComparator

noncomputable section

theorem proposition2_2 :
  ∀ (N : ℕ) (β : ℝ) (δ : ℂ) (s h : ℝ),
    0 < N → 0 < β → -(1 / 2 : ℝ) < δ.re → -(1 / 2 : ℝ) < s + δ.re →
    -(1 / 2 : ℝ) < h → h < s + δ.re + 1 / 2 →
    Integrable (jointObservable s h) (circularJacobiLaw N β δ) ∧
    Integrable (fun x => absPower (2 * h) (trace x))
      (huaPickrellLaw N β ((s : ℂ) + δ)) ∧
    jointMoment N β δ s h =
      jointMoment N β δ s 0 * (2 : ℝ) ^ (-2 * h) *
        huaPickrellMoment N β ((s : ℂ) + δ) (2 * h) := CircJacMoments.proposition2_2

theorem proposition2_3 :
  ∀ (β : ℝ) (δ : ℂ) (s : ℝ), 0 < β → -(1 / 3 : ℝ) < δ.re →
    -(1 / 3 : ℝ) < s → -(1 / 2 : ℝ) < s + δ.re →
    Summable (fun j : ℕ =>
      morrisLogIncrement β δ s j - normalizationExponent β δ s / ((j : ℝ) + 1)) ∧
    Tendsto (fun N : ℕ => jointMoment N β δ s 0 / (N : ℝ) ^ normalizationExponent β δ s)
      atTop (𝓝 (normalizationConstant β δ s)) := CircJacMoments.proposition2_3

theorem barnesNormalization :
  ∀ (β : ℝ) (δ : ℂ) (s : ℝ), 0 < β → -(1 / 3 : ℝ) < δ.re →
    -(1 / 3 : ℝ) < s → -(1 / 2 : ℝ) < s + δ.re →
    let a := 1 + δ - (β : ℂ) / 2
    let b := 1 + (starRingEnd ℂ) δ - (β : ℂ) / 2
    let c := 1 + δ + (starRingEnd ℂ) δ - (β : ℂ) / 2
    normalizationConstant β δ s =
      Real.exp (upsilon β a + upsilon β b - upsilon β c -
        upsilon β (a + s) - upsilon β (b + s) + upsilon β (c + 2 * s)).re := CircJacMoments.barnesNormalization

theorem theorem1_1Convergence :
  ∀ β : ℝ, 0 < β →
    ∃ X : ℂ → ProbabilityMeasure ℝ,
      (∀ τ : ℂ, -(1 / 2 : ℝ) < τ.re → IsHuaPickrellLimit β τ (X τ)) ∧
      (∀ τ : ℝ, -(1 / 2 : ℝ) < τ →
        Measure.map (fun x : ℝ => -x) (X τ : Measure ℝ) = (X τ : Measure ℝ)) ∧
      ∀ (s h : ℝ) (δ : ℂ), -(1 / 3 : ℝ) < δ.re → -(1 / 3 : ℝ) < s →
        0 < s + δ.re → 0 ≤ h → h < s + δ.re + 1 / 2 →
        Integrable (absPower (2 * h)) (X ((s : ℂ) + δ) : Measure ℝ) ∧
        Tendsto (fun N => normalizedJointMoment N β δ s h)
          atTop (𝓝 (circularLimit β δ s h (X ((s : ℂ) + δ)))) := CircJacMoments.theorem1_1.1

theorem theorem1_1EvenMoments :
  ∀ (β τ : ℝ) (h : ℕ) (μ : ProbabilityMeasure ℝ),
    0 < β → (h : ℝ) - 1 / 2 < τ → IsHuaPickrellLimit β τ μ →
    Integrable (fun x : ℝ => x ^ (2 * h)) (μ : Measure ℝ) ∧
    (∫ x : ℝ, x ^ (2 * h) ∂(μ : Measure ℝ)) = evenMomentFormula β τ h := CircJacMoments.theorem1_1.2.2

theorem corollary1_2 :
  ∀ (β δ s h : ℝ),
    0 < β → -(1 / 3 : ℝ) < δ → -(1 / 3 : ℝ) < s → 1 / 2 < s + δ →
    0 ≤ h → h < s + δ + 1 / 2 →
    ∃ μ : ProbabilityMeasure ℝ, IsHuaPickrellLimit β ((s + δ : ℝ) : ℂ) μ ∧
      0 < circularLimit β δ s h μ ∧
      Tendsto (fun N => normalizedJointMoment N β δ s h)
        atTop (𝓝 (circularLimit β δ s h μ)) := CircJacMoments.corollary1_2

theorem proposition5_1 :
  ∀ β : ℝ, 0 < β →
    ∃ Y : ℝ → ProbabilityMeasure ℝ,
      (∀ ν : ℝ, -1 < ν → IsLaguerreLimit β ν (Y ν) ∧
        ∀ᵐ x ∂(Y ν : Measure ℝ), 0 ≤ x) ∧
      (∀ ν r : ℝ, 0 < ν → 0 ≤ r → r < ν + 1 →
        Integrable (fun x : ℝ => x ^ r) (Y ν : Measure ℝ) ∧
        Tendsto (fun N : ℕ => laguerreMoment N β ν r / (N : ℝ) ^ r)
          atTop (𝓝 (∫ x : ℝ, x ^ r ∂(Y ν : Measure ℝ)))) ∧
      ∀ (ν : ℝ) (r : ℕ), (r : ℝ) - 1 < ν →
        Integrable (fun x : ℝ => x ^ r) (Y ν : Measure ℝ) ∧
        (∫ x : ℝ, x ^ r ∂(Y ν : Measure ℝ)) = laguerreLimitFormula β ν r := CircJacMoments.proposition5_1

end

end CircJacComparator
