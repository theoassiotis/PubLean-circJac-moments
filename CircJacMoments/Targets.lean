module

public import CircJacMoments.Ensembles
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The statements from the paper, with the observables, limiting
laws, and normalization conventions used by the proof modules. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace CircJacMoments

noncomputable section

/-- Proposition 2.2, with labelled Hua–Pickrell integration. -/
def Proposition2_2 : Prop :=
  ∀ (N : ℕ) (β : ℝ) (δ : ℂ) (s h : ℝ),
    0 < N → 0 < β → -(1 / 2 : ℝ) < δ.re → -(1 / 2 : ℝ) < s + δ.re →
    -(1 / 2 : ℝ) < h → h < s + δ.re + 1 / 2 →
    Integrable (jointObservable s h) (circularJacobiLaw N β δ) ∧
    Integrable (fun x => absPower (2 * h) (trace x))
      (huaPickrellLaw N β ((s : ℂ) + δ)) ∧
    jointMoment N β δ s h =
      jointMoment N β δ s 0 * (2 : ℝ) ^ (-2 * h) *
        huaPickrellMoment N β ((s : ℂ) + δ) (2 * h)

/-- The Morris product for the Lebesgue angle convention of (3). -/
def circularJacobiGammaMass (N : ℕ) (β : ℝ) (δ : ℂ) : ℝ :=
  (2 * Real.pi) ^ N * ∏ j ∈ Finset.range N,
    let t := 1 + (j : ℝ) * β / 2
    Real.Gamma (t + 2 * δ.re) * Real.Gamma (t + β / 2) /
      ((Real.Gamma (1 + β / 2)) * ‖Complex.Gamma ((t : ℂ) + δ)‖ ^ (2 : ℕ))

def CircularJacobiNormalization : Prop :=
  ∀ (N : ℕ) (β : ℝ) (δ : ℂ), 0 < β → -(1 / 2 : ℝ) < δ.re →
    0 < circularJacobiMass N β δ ∧ circularJacobiMass N β δ < ∞ ∧
    circularJacobiMass N β δ = ENNReal.ofReal (circularJacobiGammaMass N β δ)

def CircularJacobiZeroMoment : Prop :=
  ∀ (N : ℕ) (β : ℝ) (δ : ℂ) (s : ℝ), 0 < β → -(1 / 2 : ℝ) < δ.re →
    -(1 / 2 : ℝ) < s + δ.re →
    jointMoment N β δ s 0 =
      circularJacobiGammaMass N β (δ + s) / circularJacobiGammaMass N β δ

/-- The labelled Hua–Pickrell mass, which reduces to (9) for real parameters. -/
def huaPickrellGammaMass (N : ℕ) (β : ℝ) (τ : ℂ) : ℝ :=
  circularJacobiGammaMass N β τ /
    (2 : ℝ) ^ ((N : ℝ) + β * N * ((N : ℝ) - 1) / 2 + 2 * N * τ.re)

def HuaPickrellNormalization : Prop :=
  ∀ (N : ℕ) (β : ℝ) (τ : ℂ), 0 < β → -(1 / 2 : ℝ) < τ.re →
    weightedLaw Set.univ (huaPickrellWeight (N := N) β τ) Set.univ =
      ENNReal.ofReal (huaPickrellGammaMass N β τ)

def analyticHuaPickrellMass (N : ℕ) (β τ : ℂ) : ℂ :=
  Complex.cpow 2 (-β * N * ((N : ℂ) - 1) / 2 - 2 * N * τ) *
    (Real.pi : ℂ) ^ N * ∏ j ∈ Finset.range N,
      Complex.Gamma (β / 2 * j + 2 * τ + 1) * Complex.Gamma (β / 2 * (j + 1) + 1) /
        (Complex.Gamma (β / 2 * j + τ + 1) ^ (2 : ℕ) * Complex.Gamma (β / 2 + 1))

/-- Equations (17) and (18) use this analytic continuation of (9). -/
def AnalyticHuaPickrellNormalization : Prop :=
  ∀ (N : ℕ) (β τ : ℂ), 0 ≤ β.re → -(1 / 2 : ℝ) < τ.re →
    analyticHuaPickrellMass N β τ ≠ 0 ∧
    (∫ x : Tuple N,
      (∏ p ∈ pairs N, Complex.cpow (|x p.1 - x p.2| : ℝ) β) *
        ∏ j, Complex.cpow (1 + (x j : ℂ) ^ (2 : ℕ))
          (-β * ((N : ℂ) - 1) / 2 - 1 - τ)) =
      analyticHuaPickrellMass N β τ

/-- The labelled Laguerre mass in (35). -/
def laguerreGammaMass (N : ℕ) (β ν : ℝ) : ℝ :=
  ∏ j ∈ Finset.range N,
    Real.Gamma (ν + 1 + β / 2 * j) * Real.Gamma (1 + β / 2 * (j + 1)) /
      Real.Gamma (1 + β / 2)

def LaguerreNormalization : Prop :=
  ∀ (N : ℕ) (β ν : ℝ), 0 < β → -1 < ν →
    weightedLaw (positiveBox N) (laguerreWeight β ν) Set.univ =
      ENNReal.ofReal (laguerreGammaMass N β ν)

/-- The exponent of the ratio of the Morris products at `δ+s` and `δ`. -/
def normalizationExponent (β : ℝ) (δ : ℂ) (s : ℝ) : ℝ :=
  (2 * s ^ (2 : ℕ) + 4 * s * δ.re) / β

def morrisLogIncrement (β : ℝ) (δ : ℂ) (s : ℝ) (j : ℕ) : ℝ :=
  let t := 1 + (j : ℝ) * β / 2
  Real.log (Real.Gamma (t + 2 * δ.re + 2 * s)) -
    Real.log (Real.Gamma (t + 2 * δ.re)) +
    2 * Real.log ‖Complex.Gamma ((t : ℂ) + δ)‖ -
    2 * Real.log ‖Complex.Gamma ((t : ℂ) + δ + s)‖

/-- A convergent-series presentation of the corrected constant in (6).
The Barnes–Binet identification is a separate required theorem. -/
def normalizationConstant (β : ℝ) (δ : ℂ) (s : ℝ) : ℝ :=
  let c := normalizationExponent β δ s
  Real.exp (c * Real.eulerMascheroniConstant +
    ∑' j : ℕ, (morrisLogIncrement β δ s j - c / ((j : ℝ) + 1)))

/-- Analytic logarithm of Γ(1+w) on Re(w) > -1, via its Weierstrass series. -/
def logGammaOneAdd (w : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) * w +
    ∑' j : ℕ, (w / ((j : ℂ) + 1) - Complex.log (1 + w / ((j : ℂ) + 1)))

/-- Analytic logarithm of G(1+w) on Re(w) > -1, via its Weierstrass series. -/
def logBarnesGOneAdd (w : ℂ) : ℂ :=
  w * Real.log (2 * Real.pi) / 2 -
    (w + (1 + (Real.eulerMascheroniConstant : ℂ)) * w ^ (2 : ℕ)) / 2 +
    ∑' j : ℕ, (((j : ℂ) + 1) * Complex.log (1 + w / ((j : ℂ) + 1)) - w +
      w ^ (2 : ℕ) / (2 * ((j : ℂ) + 1)))

def upsilon (β : ℝ) (z : ℂ) : ℂ :=
  (β : ℂ) / 2 * logBarnesGOneAdd (2 * z / β) -
    (z - 1 / 2) * logGammaOneAdd (2 * z / β) +
    (∫ t in Set.Ioi (0 : ℝ),
      let u : ℂ := t
      (1 / (2 * u) - 1 / u ^ (2 : ℕ) + 1 / (u * (Complex.exp u - 1))) *
        ((Complex.exp (-u * z) - 1) / (Complex.exp (u * β / 2) - 1))) +
    z ^ (2 : ℕ) / β + z / 2

/-- Corrected (6), with the mixed drift incorporated in the exponent of N. -/
def BarnesNormalization : Prop :=
  ∀ (β : ℝ) (δ : ℂ) (s : ℝ), 0 < β → -(1 / 3 : ℝ) < δ.re →
    -(1 / 3 : ℝ) < s → -(1 / 2 : ℝ) < s + δ.re →
    let a := 1 + δ - (β : ℂ) / 2
    let b := 1 + (starRingEnd ℂ) δ - (β : ℂ) / 2
    let c := 1 + δ + (starRingEnd ℂ) δ - (β : ℂ) / 2
    normalizationConstant β δ s =
      Real.exp (upsilon β a + upsilon β b - upsilon β c -
        upsilon β (a + s) - upsilon β (b + s) + upsilon β (c + 2 * s)).re

/-- The corrected normalisation limit of Proposition 2.3. -/
def Proposition2_3 : Prop :=
  ∀ (β : ℝ) (δ : ℂ) (s : ℝ), 0 < β → -(1 / 3 : ℝ) < δ.re →
    -(1 / 3 : ℝ) < s → -(1 / 2 : ℝ) < s + δ.re →
    Summable (fun j : ℕ =>
      morrisLogIncrement β δ s j - normalizationExponent β δ s / ((j : ℝ) + 1)) ∧
    Tendsto (fun N : ℕ => jointMoment N β δ s 0 / (N : ℝ) ^ normalizationExponent β δ s)
      atTop (𝓝 (normalizationConstant β δ s))

def IsHuaPickrellLimit (β : ℝ) (τ : ℂ) (μ : ProbabilityMeasure ℝ) : Prop :=
  IsTraceLimitLaw (fun N => huaPickrellLaw N β τ) (fun x => trace x) μ

def circularLimit (β : ℝ) (δ : ℂ) (s h : ℝ) (μ : ProbabilityMeasure ℝ) : ℝ :=
  normalizationConstant β δ s * (2 : ℝ) ^ (-2 * h) *
    ∫ x, absPower (2 * h) x ∂(μ : Measure ℝ)

def normalizedJointMoment (N : ℕ) (β : ℝ) (δ : ℂ) (s h : ℝ) : ℝ :=
  jointMoment N β δ s h / (N : ℝ) ^ (normalizationExponent β δ s + 2 * h)

/-- Equation (5). One law for each `τ` serves all permissible `s, δ, h`. -/
def Theorem1_1Convergence : Prop :=
  ∀ β : ℝ, 0 < β →
    ∃ X : ℂ → ProbabilityMeasure ℝ,
      (∀ τ : ℂ, -(1 / 2 : ℝ) < τ.re → IsHuaPickrellLimit β τ (X τ)) ∧
      (∀ τ : ℝ, -(1 / 2 : ℝ) < τ →
        Measure.map (fun x : ℝ => -x) (X τ : Measure ℝ) = (X τ : Measure ℝ)) ∧
      ∀ (s h : ℝ) (δ : ℂ), -(1 / 3 : ℝ) < δ.re → -(1 / 3 : ℝ) < s →
        0 < s + δ.re → 0 ≤ h → h < s + δ.re + 1 / 2 →
        Integrable (absPower (2 * h)) (X ((s : ℂ) + δ) : Measure ℝ) ∧
        Tendsto (fun N => normalizedJointMoment N β δ s h)
          atTop (𝓝 (circularLimit β δ s h (X ((s : ℂ) + δ))))

def arm (κ : YoungDiagram) (b : ℕ × ℕ) : ℕ := κ.rowLen b.1 - (b.2 + 1)

def leg (κ : YoungDiagram) (b : ℕ × ℕ) : ℕ := κ.colLen b.2 - (b.1 + 1)

def hookProduct (α : ℝ) (κ : YoungDiagram) (b : ℕ × ℕ) : ℝ :=
  (α * ((arm κ b : ℝ) + 1) + leg κ b) * (α * arm κ b + leg κ b + 1)

def rising (x : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (x + j)

def generalizedRising (α x : ℝ) (κ : YoungDiagram) : ℝ :=
  ∏ b ∈ κ.cells, (x - (b.1 : ℝ) / α + b.2)

def evenMomentFormula (β τ : ℝ) (h : ℕ) : ℝ :=
  (-1 : ℝ) ^ h * ∑ k ∈ Finset.range (2 * h + 1), ∑ p : Nat.Partition k,
    let κ := YoungDiagram.ofPartition p
    rising (-(2 * (h : ℝ))) k * (2 : ℝ) ^ k / generalizedRising (β / 2) (4 * τ / β) κ *
      ∏ b ∈ κ.cells, (β / 2 * (b.2 : ℝ) + τ - b.1) / hookProduct (β / 2) κ b

/-- Equation (7), including the zeroth moment on the full finite-law domain. -/
def Theorem1_1EvenMoments : Prop :=
  ∀ (β τ : ℝ) (h : ℕ) (μ : ProbabilityMeasure ℝ),
    0 < β → (h : ℝ) - 1 / 2 < τ → IsHuaPickrellLimit β τ μ →
    Integrable (fun x : ℝ => x ^ (2 * h)) (μ : Measure ℝ) ∧
    (∫ x : ℝ, x ^ (2 * h) ∂(μ : Measure ℝ)) = evenMomentFormula β τ h

def Theorem1_1 : Prop :=
  Theorem1_1Convergence ∧ BarnesNormalization ∧ Theorem1_1EvenMoments

def Corollary1_2 : Prop :=
  ∀ (β δ s h : ℝ),
    0 < β → -(1 / 3 : ℝ) < δ → -(1 / 3 : ℝ) < s → 1 / 2 < s + δ →
    0 ≤ h → h < s + δ + 1 / 2 →
    ∃ μ : ProbabilityMeasure ℝ, IsHuaPickrellLimit β ((s + δ : ℝ) : ℂ) μ ∧
      0 < circularLimit β δ s h μ ∧
      Tendsto (fun N => normalizedJointMoment N β δ s h)
        atTop (𝓝 (circularLimit β δ s h μ))

def IsLaguerreLimit (β ν : ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  IsTraceLimitLaw (fun N => laguerreLaw N β ν) (fun x => reciprocalTrace x) μ

def laguerreLimitFormula (β ν : ℝ) (r : ℕ) : ℝ :=
  let α := 2 / β
  (r.factorial : ℝ) * α ^ r * ∑ p : Nat.Partition r,
    let κ := YoungDiagram.ofPartition p
    (∏ b ∈ κ.cells, (hookProduct α κ b)⁻¹) *
      ∏ j ∈ Finset.range (κ.colLen 0),
        Real.Gamma (ν + β / 2 * j + 1 - κ.rowLen j) / Real.Gamma (ν + β / 2 * j + 1)

/-- Proposition 5.1 with `Y` scaled for the logarithmic derivative in (35). -/
def Proposition5_1 : Prop :=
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
        (∫ x : ℝ, x ^ r ∂(Y ν : Measure ℝ)) = laguerreLimitFormula β ν r

end

end CircJacMoments
