module

public import CircJacMoments.BarnesNormalization
public import CircJacMoments.Corollary12
public import CircJacMoments.EvenMomentFormulaProof
public import CircJacMoments.ForresterIntegerSeed

/-! Theorem 1.1 and Corollary 1.2 with the integer slice of Theorem 2.4 as an explicit premise. -/

@[expose] public section

namespace CircJacMoments

theorem theorem1_1EvenMoments_of_forrester (hF : ForresterIntegerLimit) :
    Theorem1_1EvenMoments :=
  theorem1_1EvenMoments_of_integer_agreement (forresterIntegerSeed hF)

theorem theorem1_1_of_forrester (hF : ForresterIntegerLimit) : Theorem1_1 :=
  ⟨theorem1_1Convergence, barnesNormalization, theorem1_1EvenMoments_of_forrester hF⟩

theorem corollary1_2_of_forrester (hF : ForresterIntegerLimit) : Corollary1_2 :=
  corollary1_2_of_evenMoments (theorem1_1EvenMoments_of_forrester hF)

end CircJacMoments
