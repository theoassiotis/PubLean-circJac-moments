module
import CircJacMoments
open Filter MeasureTheory CircJacMoments
open scoped Topology
example : ∀ (N : ℕ) (β : ℝ) (δ : ℂ) (s h : ℝ),
    0 < N → 0 < β → -(1 / 2 : ℝ) < δ.re → -(1 / 2 : ℝ) < s + δ.re →
    -(1 / 2 : ℝ) < h → h < s + δ.re + 1 / 2 →
    Integrable (jointObservable s h) (circularJacobiLaw N β δ) ∧
    Integrable (fun x => absPower (2 * h) (trace x))
      (huaPickrellLaw N β ((s : ℂ) + δ)) ∧
    jointMoment N β δ s h = jointMoment N β δ s 0 * (2 : ℝ) ^ (-2 * h) *
      huaPickrellMoment N β ((s : ℂ) + δ) (2 * h) := proposition2_2
example : ∀ (β : ℝ) (δ : ℂ) (s : ℝ), 0 < β → -(1 / 3 : ℝ) < δ.re →
    -(1 / 3 : ℝ) < s → -(1 / 2 : ℝ) < s + δ.re →
    let c := (2 * s ^ (2 : ℕ) + 4 * s * δ.re) / β
    Summable (fun j : ℕ => morrisLogIncrement β δ s j - c / ((j : ℝ) + 1)) ∧
    Tendsto (fun N : ℕ => jointMoment N β δ s 0 / (N : ℝ) ^ c) atTop
      (𝓝 (normalizationConstant β δ s)) := proposition2_3
example : ∀ β : ℝ, 0 < β → ∃ X : ℂ → ProbabilityMeasure ℝ,
    (∀ τ : ℂ, -(1 / 2 : ℝ) < τ.re → IsHuaPickrellLimit β τ (X τ)) ∧
    (∀ τ : ℝ, -(1 / 2 : ℝ) < τ →
      Measure.map (fun x : ℝ => -x) (X τ : Measure ℝ) = (X τ : Measure ℝ)) ∧
    ∀ (s h : ℝ) (δ : ℂ), -(1 / 3 : ℝ) < δ.re → -(1 / 3 : ℝ) < s →
      0 < s + δ.re → 0 ≤ h → h < s + δ.re + 1 / 2 →
      Integrable (absPower (2 * h)) (X ((s : ℂ) + δ) : Measure ℝ) ∧
      Tendsto (fun N : ℕ => jointMoment N β δ s h /
        (N : ℝ) ^ ((2 * s ^ (2 : ℕ) + 4 * s * δ.re) / β + 2 * h)) atTop
        (𝓝 (normalizationConstant β δ s * (2 : ℝ) ^ (-2 * h) *
          ∫ x, |x| ^ (2 * h) ∂(X ((s : ℂ) + δ) : Measure ℝ))) := theorem1_1.1
example : ∀ (β τ : ℝ) (h : ℕ), 0 < β → (h : ℝ) - 1 / 2 < τ →
    ∃ μ : ProbabilityMeasure ℝ, IsHuaPickrellLimit β τ μ ∧
      Integrable (fun x : ℝ => x ^ (2 * h)) (μ : Measure ℝ) ∧
      (∫ x : ℝ, x ^ (2 * h) ∂(μ : Measure ℝ)) = evenMomentFormula β τ h := by
  intro β τ h hβ hτ
  obtain ⟨X, hX, _, _⟩ := theorem1_1.1 β hβ
  have hτ' : -(1 / 2 : ℝ) < (τ : ℂ).re := by
    rw [Complex.ofReal_re]
    have : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  exact ⟨X τ, hX τ hτ', theorem1_1.2.2 β τ h (X τ) hβ hτ (hX τ hτ')⟩
example : ∀ (β δ s h : ℝ),
    0 < β → -(1 / 3 : ℝ) < δ → -(1 / 3 : ℝ) < s → 1 / 2 < s + δ →
    0 ≤ h → h < s + δ + 1 / 2 →
    ∃ μ : ProbabilityMeasure ℝ, IsHuaPickrellLimit β ((s + δ : ℝ) : ℂ) μ ∧
      0 < circularLimit β δ s h μ ∧
      Tendsto (fun N => normalizedJointMoment N β δ s h)
        atTop (𝓝 (circularLimit β δ s h μ)) := corollary1_2
example : ∀ β : ℝ, 0 < β → ∃ Y : ℝ → ProbabilityMeasure ℝ,
    (∀ ν : ℝ, -1 < ν → IsLaguerreLimit β ν (Y ν) ∧
      ∀ᵐ x ∂(Y ν : Measure ℝ), 0 ≤ x) ∧
    (∀ ν r : ℝ, 0 < ν → 0 ≤ r → r < ν + 1 →
      Integrable (fun x : ℝ => x ^ r) (Y ν : Measure ℝ) ∧
      Tendsto (fun N : ℕ => laguerreMoment N β ν r / (N : ℝ) ^ r) atTop
        (𝓝 (∫ x : ℝ, x ^ r ∂(Y ν : Measure ℝ)))) ∧
    ∀ (ν : ℝ) (r : ℕ), (r : ℝ) - 1 < ν →
      Integrable (fun x : ℝ => x ^ r) (Y ν : Measure ℝ) ∧
      (∫ x : ℝ, x ^ r ∂(Y ν : Measure ℝ)) = laguerreLimitFormula β ν r := proposition5_1
#print axioms proposition2_2
#print axioms proposition2_3
#print axioms barnesNormalization
#print axioms theorem1_1
#print axioms corollary1_2
#print axioms proposition5_1
