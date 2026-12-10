module

public import OrbitalBeta.Boundary.MainResults
public import OrbitalBeta.Boundary.MixtureConstruction
public import OrbitalBeta.Foundations.DiagonalMoments
public import OrbitalBetaRandomEntire.AnalyticExport
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Equation (15) of Proposition 3.9. Given the O–V parameter, the diagonal
coordinates are independent with common mean `gamma1`. Hölder's inequality at
the rank-one moment order justifies integrating their product in the mixture. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace CircJacMoments

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations OrbitalBetaRandomEntire

private theorem integral_diagonal_prod_pure (t : PositiveTheta) (B : BoundaryInterface t)
    (ω : Omega) (r : ℕ) :
    (∫ a, ∏ i : Fin r, diagonal a i.val ∂(B.pure ω : Measure Draft.Array)) = ω.gamma1 ^ r := by
  have hi := ((B.classification.2.2.2.1 ω).1).precomp
    (g := (Fin.val : Fin r → ℕ)) Fin.val_injective
  have hm := (B.classification.2.2.2.2 ω).2.2
  rw [hi.integral_fun_prod_eq_prod_integral
    (fun i => (measurable_diagonal i.val).aestronglyMeasurable)]
  have h (i : Fin r) :
      (∫ a, diagonal a i.val ∂(B.pure ω : Measure Draft.Array)) = ω.gamma1 := by
    calc
      _ = ∫ x : ℝ, x ∂Measure.map (fun a => diagonal a i.val) (B.pure ω : Measure Draft.Array) :=
        (integral_map (measurable_diagonal i.val).aemeasurable aestronglyMeasurable_id).symm
      _ = _ := by rw [hm i.val, integral_id_finiteDiagonalLaw]
  simp [h]

private theorem integrable_diagonal_prod_of_marginals (M : Law) (r : ℕ) (hr : 0 < r)
    (hmap : ∀ i : ℕ, Measure.map (fun a => diagonal a i) (M : Measure Draft.Array) =
      Measure.map (fun a => diagonal a 0) (M : Measure Draft.Array))
    (h₀ : Integrable (fun a => |diagonal a 0| ^ r) (M : Measure Draft.Array)) :
    Integrable (fun a => ∏ i : Fin r, diagonal a i.val) (M : Measure Draft.Array) := by
  have hn : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have hmeas : Measurable (fun x : ℝ => |x| ^ r) := continuous_abs.measurable.pow_const r
  have hcast (i : ℕ) : Integrable (fun a => |diagonal a i| ^ r) (M : Measure Draft.Array) := by
    change Integrable ((fun x : ℝ => |x| ^ r) ∘ fun a => diagonal a i) (M : Measure Draft.Array)
    rw [← integrable_map_measure hmeas.aestronglyMeasurable
      (measurable_diagonal i).aemeasurable, hmap i,
      integrable_map_measure hmeas.aestronglyMeasurable (measurable_diagonal 0).aemeasurable]
    exact h₀
  have hp (i : Fin r) (_ : i ∈ Finset.univ) :
      MemLp (fun a => diagonal a i.val) (r : ℝ≥0∞) (M : Measure Draft.Array) := by
    apply (integrable_norm_rpow_iff (measurable_diagonal i.val).aestronglyMeasurable
      hn (ENNReal.natCast_ne_top r)).1
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using hcast i.val
  have he : (∑ _i : Fin r, (r : ℝ≥0∞)⁻¹)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top r), inv_one]
  have h := MemLp.fun_prod hp
  rw [he, memLp_one_iff_integrable] at h
  exact h

/-- Equation (15) for a coherent law, using the exact O–V mixture interface. -/
theorem gamma1_pow_eq_diagonal_prod_of_boundaryInterface (t : PositiveTheta)
    (B : BoundaryInterface t) (M : Law) (hM : Coherent B.links M) (r : ℕ) (hr : 0 < r)
    (h₀ : Integrable (fun a => |diagonal a 0| ^ r) (M : Measure Draft.Array)) :
    Integrable (fun a => ∏ i : Fin r, diagonal a i.val) (M : Measure Draft.Array) ∧
      Integrable (fun a => (ovBoundary a).gamma1 ^ r) (M : Measure Draft.Array) ∧
      (∫ a, (ovBoundary a).gamma1 ^ r ∂(M : Measure Draft.Array)) =
        ∫ a, ∏ i : Fin r, diagonal a i.val ∂(M : Measure Draft.Array) := by
  obtain ⟨ν, hν⟩ := B.mixture.2.2.2 M hM
  have hFormula : MixtureFormula B.pure ν M := hν ▸ (B.mixture.2.1 ν).2
  have hmap (i : ℕ) : Measure.map (fun a => diagonal a i) (M : Measure Draft.Array) =
      Measure.map (fun a => diagonal a 0) (M : Measure Draft.Array) := by
    ext E hE
    rw [Measure.map_apply (measurable_diagonal i) hE, hFormula _ ((measurable_diagonal i) hE),
      Measure.map_apply (measurable_diagonal 0) hE, hFormula _ ((measurable_diagonal 0) hE)]
    apply lintegral_congr
    intro ω
    rw [← Measure.map_apply (measurable_diagonal i) hE,
      ← Measure.map_apply (measurable_diagonal 0) hE]
    exact congrArg (fun μ : Measure ℝ => μ E) ((B.classification.2.2.2.1 ω).2.1 i)
  let κ := pureKernel B.pure B.mixture.1
  have hMix : (M : Measure Draft.Array) = κ ∘ₘ (ν : Measure Omega) := by
    exact congrArg (fun P : Law => (P : Measure Draft.Array))
      (mixtureLaw_unique B.pure B.mixture.1 ν M hFormula)
  have hBoundary : Measure.map ovBoundary (M : Measure Draft.Array) = (ν : Measure Omega) :=
    mixture_boundary_pushforward B.pure B.recovery.choose_spec.2.1 ν M hFormula
  let f : Draft.Array → ℝ := fun a => ∏ i : Fin r, diagonal a i.val
  have hProd : Integrable f (M : Measure Draft.Array) :=
    integrable_diagonal_prod_of_marginals M r hr hmap h₀
  have hComposed : Integrable f ((κ ∘ₖ Kernel.const Unit (ν : Measure Omega)) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, ← hMix]
  have hPure (ω : Omega) : (∫ a, f a ∂κ ω) = ω.gamma1 ^ r :=
    integral_diagonal_prod_pure t B ω r
  have hGamma : Measurable (fun ω : Omega => ω.gamma1 ^ r) := measurable_gamma1.pow_const r
  have hGammaInt : Integrable (fun ω : Omega => ω.gamma1 ^ r) (ν : Measure Omega) := by
    have h := hComposed.integral_comp
    rw [Kernel.const_apply] at h
    simp_rw [hPure] at h
    exact h
  refine ⟨hProd, ?_, ?_⟩
  · rw [← hBoundary] at hGammaInt
    exact hGammaInt.comp_aemeasurable measurable_ovBoundary.aemeasurable
  calc
    _ = ∫ ω, ω.gamma1 ^ r ∂(ν : Measure Omega) := by
      rw [← hBoundary, integral_map measurable_ovBoundary.aemeasurable hGamma.aestronglyMeasurable]
    _ = _ := by
      rw [show (fun a => ∏ i : Fin r, diagonal a i.val) = f from rfl, hMix,
        Measure.comp_eq_comp_const_apply, Kernel.integral_comp hComposed,
        Kernel.const_apply]
      simp_rw [hPure]

/-- Proposition 3.9, equation (15), for the actual finite-positive orbital β
boundary. The common moment order is the number of distinct coordinates. -/
theorem gamma1_pow_eq_diagonal_prod (t : PositiveTheta) (M : Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) (r : ℕ) (hr : 0 < r)
    (h₀ : Integrable (fun a => |diagonal a 0| ^ r) (M : Measure Draft.Array)) :
    Integrable (fun a => ∏ i : Fin r, diagonal a i.val) (M : Measure Draft.Array) ∧
      Integrable (fun a => (ovBoundary a).gamma1 ^ r) (M : Measure Draft.Array) ∧
      (∫ a, (ovBoundary a).gamma1 ^ r ∂(M : Measure Draft.Array)) =
        ∫ a, ∏ i : Fin r, diagonal a i.val ∂(M : Measure Draft.Array) := by
  have hLinks := isDixonAnderson_unique (boundaryInterface t).links_spec
    (dixonAnderson_spec (.finite t))
  exact gamma1_pow_eq_diagonal_prod_of_boundaryInterface t (boundaryInterface t) M
    (hLinks ▸ hM) r hr h₀

/-- Equation (15) on the native array space used by the Hua–Pickrell laws. -/
theorem native_gamma1_pow_eq_diagonal_prod (t : PositiveTheta)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) (r : ℕ) (hr : 0 < r)
    (h₀ : Integrable (fun a => |diagonal (forgetArray a) 0| ^ r)
      (M : Measure OV.InterlacingArray)) :
    Integrable (fun a => ∏ i : Fin r, diagonal (forgetArray a) i.val)
      (M : Measure OV.InterlacingArray) ∧
    Integrable (fun a => (nativeArrayBoundary a).gamma1 ^ r)
      (M : Measure OV.InterlacingArray) ∧
    (∫ a, (nativeArrayBoundary a).gamma1 ^ r ∂(M : Measure OV.InterlacingArray)) =
      ∫ a, ∏ i : Fin r, diagonal (forgetArray a) i.val
        ∂(M : Measure OV.InterlacingArray) := by
  have hFirst : Measurable (fun a : Draft.Array => |diagonal a 0| ^ r) :=
    (continuous_abs.measurable.comp (measurable_diagonal 0)).pow_const r
  have h₀' : Integrable (fun a : Draft.Array => |diagonal a 0| ^ r)
      (forgetLaw M : Measure Draft.Array) := by
    rw [forgetLaw_coe]
    exact (integrable_map_measure hFirst.aestronglyMeasurable
      measurable_forgetArray.aemeasurable).2 h₀
  obtain ⟨hProd, hGamma, hEq⟩ :=
    gamma1_pow_eq_diagonal_prod t (forgetLaw M) (coherent_forgetLaw t M hM) r hr h₀'
  rw [forgetLaw_coe] at hProd hGamma hEq
  refine ⟨hProd.comp_aemeasurable measurable_forgetArray.aemeasurable,
    hGamma.comp_aemeasurable measurable_forgetArray.aemeasurable, ?_⟩
  rw [integral_map measurable_forgetArray.aemeasurable hGamma.aestronglyMeasurable,
    integral_map measurable_forgetArray.aemeasurable hProd.aestronglyMeasurable] at hEq
  exact hEq

end CircJacMoments
