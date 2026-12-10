module

public import CircJacMoments.HuaPickrellMassRecurrence
public import CircJacMoments.HuaPickrellResidues
public import CircJacMoments.HuaPickrellScalar
public import CircJacMoments.HuaPickrellMoments
public import CircJacMoments.MorrisTail

/-! The exact normalisation and the convergence part of Theorem 1.1. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CircJacMoments

theorem huaIntegralEvaluation : HuaIntegralEvaluation := by
  intro N p b θ hθ hshape hp
  apply huaIntegralConstant_eq_gamma_of_lintegral_scalar N p b θ hθ hshape
  change (∫⁻ x : ℝ, ENNReal.ofReal (huaPickrellScalarWeight p b x)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_huaPickrellScalar p b hp)
    (ae_of_all _ fun x => (huaPickrellScalarWeight_pos p b x).le)]
  exact congrArg ENNReal.ofReal (integral_huaPickrellScalar p b hp)

/-- Equation (9), in the labelled convention and for the full conjugate-tilt domain. -/
theorem huaPickrellNormalization : HuaPickrellNormalization :=
  huaPickrellNormalization_of_huaIntegral huaIntegralEvaluation

/-- The exact Morris normalising product in (3). -/
theorem circularJacobiNormalization : CircularJacobiNormalization :=
  circularJacobiNormalization_of_huaPickrell huaPickrellNormalization

theorem circularJacobiZeroMoment : CircularJacobiZeroMoment :=
  circularJacobiZeroMoment_of_normalization circularJacobiNormalization

/-- The normalisation limit, in its convergent-series form. -/
theorem proposition2_3 : Proposition2_3 :=
  proposition2_3_of_huaPickrellNormalization huaPickrellNormalization

/-- The convergence and symmetry assertions in (5). -/
theorem theorem1_1Convergence : Theorem1_1Convergence :=
  theorem1_1Convergence_of_proposition2_3 proposition2_3

end CircJacMoments
