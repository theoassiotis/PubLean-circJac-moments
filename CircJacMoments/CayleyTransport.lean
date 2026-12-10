module

public import CircJacMoments.Cayley
public import CircJacMoments.Ensembles
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The coordinatewise Cayley change of variables on labelled tuples. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

def cayleyAngles {N : ℕ} (x : Tuple N) : Tuple N :=
  fun j => cayleyAngle (x j)

def cayleyCoordinates {N : ℕ} (θ : Tuple N) : Tuple N :=
  fun j => cayleyCoordinate (θ j)

def cayleyJacobian {N : ℕ} (x : Tuple N) : ℝ :=
  ∏ j, (2 / (1 + x j ^ (2 : ℕ)))

theorem cayleyAngles_mem_circleBox {N : ℕ} (x : Tuple N) :
    cayleyAngles x ∈ circleBox N :=
  fun j => cayleyAngle_mem_circle (x j)

@[simp] theorem cayleyCoordinates_cayleyAngles {N : ℕ} (x : Tuple N) :
    cayleyCoordinates (cayleyAngles x) = x :=
  funext fun j => cayleyCoordinate_cayleyAngle (x j)

theorem cayleyAngles_cayleyCoordinates {N : ℕ} {θ : Tuple N} (hθ : θ ∈ circleBox N) :
    cayleyAngles (cayleyCoordinates θ) = θ :=
  funext fun j => cayleyAngle_cayleyCoordinate (θ j) (hθ j)

theorem measurable_cayleyAngles (N : ℕ) : Measurable (@cayleyAngles N) := by
  unfold cayleyAngles cayleyAngle
  fun_prop

theorem measurable_cayleyCoordinates (N : ℕ) : Measurable (@cayleyCoordinates N) := by
  unfold cayleyCoordinates cayleyCoordinate
  fun_prop

theorem measurableSet_circleBox (N : ℕ) : MeasurableSet (circleBox N) := by
  have hset : circleBox N = ⋂ j : Fin N, (fun θ : Tuple N => θ j) ⁻¹' Ioo 0 (2 * Real.pi) := by
    ext θ
    simp [circleBox]
  rw [hset]
  exact MeasurableSet.iInter fun _ => measurableSet_Ioo.preimage (measurable_pi_apply _)

theorem image_cayleyAngles (N : ℕ) : cayleyAngles '' (univ : Set (Tuple N)) = circleBox N := by
  ext θ
  constructor
  · rintro ⟨x, -, rfl⟩
    exact cayleyAngles_mem_circleBox x
  · intro hθ
    exact ⟨cayleyCoordinates θ, mem_univ _, cayleyAngles_cayleyCoordinates hθ⟩

private def cayleyAnglesFDeriv {N : ℕ} (x : Tuple N) : Tuple N →L[ℝ] Tuple N :=
  ContinuousLinearMap.pi fun j => (2 / (1 + x j ^ (2 : ℕ))) • ContinuousLinearMap.proj j

private theorem hasFDerivAt_cayleyAngles {N : ℕ} (x : Tuple N) :
    HasFDerivAt cayleyAngles (cayleyAnglesFDeriv x) x := by
  apply hasFDerivAt_pi.mpr
  intro j
  change HasFDerivAt (fun z : Tuple N => cayleyAngle (z j))
    ((2 / (1 + x j ^ (2 : ℕ))) • ContinuousLinearMap.proj j) x
  exact HasDerivAt.comp_hasFDerivAt (h₂ := cayleyAngle) (f := fun z : Tuple N => z j) x
    (hasDerivAt_cayleyAngle (x j))
    (ContinuousLinearMap.proj j : Tuple N →L[ℝ] ℝ).hasFDerivAt

private theorem cayleyAnglesFDeriv_det {N : ℕ} (x : Tuple N) :
    (cayleyAnglesFDeriv x).det = cayleyJacobian x := by
  have hm : LinearMap.toMatrix' (cayleyAnglesFDeriv x).toLinearMap =
      Matrix.diagonal (fun j => (2 / (1 + x j ^ (2 : ℕ)) : ℝ)) := by
    ext i j
    simp [LinearMap.toMatrix', cayleyAnglesFDeriv, Matrix.diagonal_apply, Pi.single_apply]
  change (cayleyAnglesFDeriv x).toLinearMap.det = cayleyJacobian x
  rw [← LinearMap.det_toMatrix', hm, Matrix.det_diagonal, cayleyJacobian]

theorem cayleyJacobian_pos {N : ℕ} (x : Tuple N) : 0 < cayleyJacobian x := by
  unfold cayleyJacobian
  exact Finset.prod_pos fun j _ => by positivity

/-- The coordinatewise substitution from the angular box to the full line product. -/
theorem lintegral_cayleyAngles {N : ℕ} (g : Tuple N → ℝ≥0∞) :
    (∫⁻ θ in circleBox N, g θ) =
      ∫⁻ x, ENNReal.ofReal (cayleyJacobian x) * g (cayleyAngles x) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    MeasurableSet.univ (fun x _ => (hasFDerivAt_cayleyAngles (N := N) x).hasFDerivWithinAt)
    ((Function.LeftInverse.injective cayleyCoordinates_cayleyAngles).injOn) g
  simpa only [image_cayleyAngles, Measure.restrict_univ, cayleyAnglesFDeriv_det,
    abs_of_pos (cayleyJacobian_pos _)] using h

/-- Transport of a density by the coordinatewise Cayley chart. The sole
pointwise input identifies the product of the angular weight and the Jacobian. -/
theorem map_cayleyCoordinates_weightedLaw {N : ℕ} (angular linear : Tuple N → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hweight : ∀ x, cayleyJacobian x * angular (cayleyAngles x) = c * linear x) :
    Measure.map cayleyCoordinates (weightedLaw (circleBox N) angular) =
      ENNReal.ofReal c • weightedLaw Set.univ linear := by
  ext s hs
  have hpre := hs.preimage (measurable_cayleyCoordinates N)
  simp only [Measure.map_apply (measurable_cayleyCoordinates N) hs, weightedLaw,
    withDensity_apply _ hpre, Measure.smul_apply, smul_eq_mul, Measure.restrict_univ,
    withDensity_apply _ hs]
  rw [← lintegral_indicator hpre, lintegral_cayleyAngles, ← lintegral_indicator hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem, mem_preimage, cayleyCoordinates_cayleyAngles, hx]
    rw [← ENNReal.ofReal_mul (cayleyJacobian_pos x).le, ← ENNReal.ofReal_mul hc, hweight]
  · simp [hx, indicator_of_notMem]

end

end CircJacMoments
