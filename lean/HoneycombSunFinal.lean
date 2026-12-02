import M7Boundary.SunAmplitudeGauge
import M7GNS.SunLiftAmplitudeInput

/-! The explicit uniform Kastoryano-boundary gap of the open radius-200
honeycomb AKLT family, and its physical GNS counterpart. -/

namespace M7Lean.GNS

open RootedKP.Honeycomb

theorem sunPackedAngle_actual : SunPackedAngleEstimate := sunPackedAngle_of_amplitude sunPackedAmplitudeInput

theorem honeycomb_sun_open_strict_gap (F : Rectangle)
    (hq : 406 ≤ sunAxisSpan false F) (hr : 406 ≤ sunAxisSpan true F)
    (μ : ℝ) (hμ : μ ∈ spectrum ℝ (sunHamiltonian F)) (hp : 0 < μ) :
    (1/2:ℝ) ^ (29+36*4^(1972548050:ℕ)) < μ := by
  simpa only [honeycombSunGapTarget,akltSeedSites_eq] using
    sun_open_spectrum_of_packedAngle sunPackedAngle_actual F hq hr μ hμ hp

theorem honeycomb_sun_gns_strict_gap :
    (1/2:ℝ) ^ (29+36*4^(1972548050:ℕ)) < honeycombSunGapMargin ∧
      SunHoneycombGNSLimit honeycombSunGapMargin := by
  simpa only [honeycombSunGapTarget,akltSeedSites_eq] using sun_gns_of_packedAngle sunPackedAngle_actual

end M7Lean.GNS
