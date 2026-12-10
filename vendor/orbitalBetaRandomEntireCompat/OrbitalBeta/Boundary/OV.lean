module

public import OrbitalBeta.Foundations.OVExtractor
public import OrbitalBeta.Foundations.OVLimits

/-! Documentation modified for this distribution. Checked deterministic boundary exports. These give no almost-sure
convergence claim for an arbitrary coherent orbital law. -/
@[expose] public section
noncomputable section
namespace OrbitalBeta

/-- A measurable O–V extractor, with no boundary-classification hypothesis. -/
theorem measurableOVExtractor : Draft.MeasurableOVExtractor :=
  Foundations.measurableOVExtractor

/-- Remark 1.10 with the transported topology and raw coordinates. -/
theorem omegaBorelCompatibility : Draft.OmegaBorelCompatibility :=
  Foundations.omega_borelCompatibility

end OrbitalBeta
