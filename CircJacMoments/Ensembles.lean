module

public import CircJacMoments.Characteristic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Finite ensembles and observables from equations (1), (3), (8) and (35).

The densities here are on labelled tuples. Sorting gives the paper's ordered
real ensembles, with the chamber factor `N!`. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal Topology

namespace CircJacMoments

noncomputable section

def positiveBox (N : ℕ) : Set (Tuple N) :=
  {x | ∀ j, 0 < x j}

def circularJacobiWeight {N : ℕ} (β : ℝ) (δ : ℂ) (θ : Tuple N) : ℝ :=
  (∏ p ∈ pairs N, ‖anglePoint (θ p.1) - anglePoint (θ p.2)‖ ^ β) *
    ∏ j, (2 * Real.sin (θ j / 2)) ^ (2 * δ.re) *
      Real.exp (δ.im * (θ j - Real.pi))

def huaPickrellWeight {N : ℕ} (β : ℝ) (τ : ℂ) (x : Tuple N) : ℝ :=
  (∏ p ∈ pairs N, |x p.1 - x p.2| ^ β) *
    ∏ j, (1 + x j ^ (2 : ℕ)) ^ (-τ.re - β * ((N : ℝ) - 1) / 2 - 1) *
      Real.exp (2 * τ.im * Real.arctan (x j))

def laguerreWeight {N : ℕ} (β ν : ℝ) (x : Tuple N) : ℝ :=
  (∏ p ∈ pairs N, |x p.1 - x p.2| ^ β) *
    ∏ j, (x j) ^ ν * Real.exp (-x j)

def weightedLaw {N : ℕ} (s : Set (Tuple N)) (w : Tuple N → ℝ) : Measure (Tuple N) :=
  (volume.restrict s).withDensity (fun x => ENNReal.ofReal (w x))

def normalize {α : Type*} [MeasurableSpace α] (μ : Measure α) : Measure α :=
  (μ Set.univ)⁻¹ • μ

def circularJacobiMass (N : ℕ) (β : ℝ) (δ : ℂ) : ℝ≥0∞ :=
  weightedLaw (circleBox N) (circularJacobiWeight β δ) Set.univ

def circularJacobiLaw (N : ℕ) (β : ℝ) (δ : ℂ) : Measure (Tuple N) :=
  normalize (weightedLaw (circleBox N) (circularJacobiWeight β δ))

def huaPickrellLaw (N : ℕ) (β : ℝ) (τ : ℂ) : Measure (Tuple N) :=
  normalize (weightedLaw Set.univ (huaPickrellWeight (N := N) β τ))

def laguerreLaw (N : ℕ) (β ν : ℝ) : Measure (Tuple N) :=
  normalize (weightedLaw (positiveBox N) (laguerreWeight β ν))

def jointObservable {N : ℕ} (s h : ℝ) (θ : Tuple N) : ℝ :=
  |realCharacteristic θ 0| ^ (2 * s - 2 * h) *
    |deriv (realCharacteristic θ) 0| ^ (2 * h)

def jointMoment (N : ℕ) (β : ℝ) (δ : ℂ) (s h : ℝ) : ℝ :=
  ∫ θ, jointObservable s h θ ∂circularJacobiLaw N β δ

def absPower (p : ℝ) (x : ℝ) : ℝ := |x| ^ p

def huaPickrellMoment (N : ℕ) (β : ℝ) (τ : ℂ) (p : ℝ) : ℝ :=
  ∫ x, absPower p (trace x) ∂huaPickrellLaw N β τ

def reciprocalTrace {N : ℕ} (x : Tuple N) : ℝ := ∑ j, (x j)⁻¹

def laguerreCharacteristic {N : ℕ} (x : Tuple N) (t : ℝ) : ℝ :=
  ∏ j, (t - x j)

def laguerreObservable {N : ℕ} (r : ℝ) (x : Tuple N) : ℝ :=
  |deriv (fun t => Real.log |laguerreCharacteristic x t|) 0| ^ r

def laguerreMoment (N : ℕ) (β ν r : ℝ) : ℝ :=
  ∫ x, laguerreObservable r x ∂laguerreLaw N β ν

/-- Characterisation of the limit law by weak convergence of the scaled row statistic.
The construction will use an almost sure limit on the coherent array. -/
def IsTraceLimitLaw
    (rowLaw : (N : ℕ) → Measure (Tuple N))
    (rowTrace : {N : ℕ} → Tuple N → ℝ)
    (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, Tendsto
    (fun N => ∫ x, f (rowTrace x / N) ∂rowLaw N)
    atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ)))

end

end CircJacMoments
