import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.TiltedCircleProjection

namespace ProjectionPhysics.TiltedMassRatio

open ProjectionPhysics
open ProjectionPhysics.TiltedCircleProjection
open ProjectionPhysics.EllipticRadiusPerturbation
open ProjectionPhysics.CompactFiberSpectrumValidation

theorem tilted_denominator_eq (T : TiltedCircleMode) :
    T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
        ampYsq (ellipticPlaneModeOfTilt T) / 2 =
      T.c ^ 2 * (5 + 2 * Real.sin T.φ ^ 2) / 8 := by
  unfold ampXsq ampYsq
  have href : refOmegaSq (ellipticPlaneModeOfTilt T) =
      T.c ^ 2 / (4 * T.R0 ^ 2) := by
    simpa [ellipticPlaneModeOfTilt] using refOmegaSq_eq (ellipticPlaneModeOfTilt T)
  rw [href]
  simp [ellipticPlaneModeOfTilt, tiltedRx, tiltedRy]
  field_simp [T.R0_ne]
  have htrig := Real.sin_sq_add_cos_sq T.φ
  nlinarith

theorem tilted_denominator_ne_zero (T : TiltedCircleMode) :
    T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
        ampYsq (ellipticPlaneModeOfTilt T) / 2 ≠ 0 := by
  rw [tilted_denominator_eq]
  have hcpos : 0 < T.c ^ 2 := sq_pos_of_ne_zero T.c_ne
  have hfacpos : 0 < 5 + 2 * Real.sin T.φ ^ 2 := by positivity
  positivity

theorem tilted_mass_ratio (T : TiltedCircleMode)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (weightsFromSquares
        (ampXsq (ellipticPlaneModeOfTilt T))
        (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l -
        energyX (weightsFromSquares
        (ampXsq (ellipticPlaneModeOfTilt T))
        (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l) /
      (energyZ (weightsFromSquares
        (ampXsq (ellipticPlaneModeOfTilt T))
        (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l -
        energyX (weightsFromSquares
        (ampXsq (ellipticPlaneModeOfTilt T))
        (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l) =
      Real.sin T.φ ^ 2 / (5 + 2 * Real.sin T.φ ^ 2) := by
  have h := tilted_gap_ratio_numerator T (tilted_denominator_ne_zero T) l hgap
  rw [h, tilted_denominator_eq]
  have hc2 : T.c ^ 2 ≠ 0 := pow_ne_zero 2 T.c_ne
  field_simp [hc2, T.c_ne]

theorem solve_tilt_from_ratio {s ρ : ℝ}
    (hden : 5 + 2 * s ≠ 0)
    (hr : s / (5 + 2 * s) = ρ)
    (hρ : 1 - 2 * ρ ≠ 0) :
    s = 5 * ρ / (1 - 2 * ρ) := by
  have hden' : 5 + s * 2 ≠ 0 := by
    intro h
    apply hden
    nlinarith
  have hρ' : 1 - ρ * 2 ≠ 0 := by
    intro h
    apply hρ
    nlinarith
  field_simp [hden'] at hr
  field_simp [hρ']
  nlinarith

theorem observed_ratio_gives_sin_sq (T : TiltedCircleMode)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0)
    (hobs :
      (energyY (weightsFromSquares
          (ampXsq (ellipticPlaneModeOfTilt T))
          (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l -
          energyX (weightsFromSquares
          (ampXsq (ellipticPlaneModeOfTilt T))
          (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l) /
        (energyZ (weightsFromSquares
          (ampXsq (ellipticPlaneModeOfTilt T))
          (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l -
          energyX (weightsFromSquares
          (ampXsq (ellipticPlaneModeOfTilt T))
          (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l) = (3 / 100 : ℝ)) :
    Real.sin T.φ ^ 2 = 15 / 94 := by
  have h := tilted_mass_ratio T l hgap
  rw [hobs] at h
  have hden : 5 + 2 * Real.sin T.φ ^ 2 ≠ 0 := by positivity
  have hρ : 1 - 2 * (3 / 100 : ℝ) ≠ 0 := by norm_num
  have hs := solve_tilt_from_ratio hden h.symm hρ
  norm_num at hs ⊢
  exact hs

def TiltAngleDerivedFromObservation : Prop := False

theorem tilt_angle_not_derived_from_observation :
    ¬ TiltAngleDerivedFromObservation := by
  intro h
  exact h

end ProjectionPhysics.TiltedMassRatio
