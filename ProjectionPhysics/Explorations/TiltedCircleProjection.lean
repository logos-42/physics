import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.EllipticRadiusPerturbation

namespace ProjectionPhysics.TiltedCircleProjection

open ProjectionPhysics
open ProjectionPhysics.EllipticRadiusPerturbation
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.CompactFiberSpectrumValidation

structure TiltedCircleMode where
  R0 : ℝ
  c : ℝ
  φ : ℝ
  R0_ne : R0 ≠ 0
  c_ne : c ≠ 0

noncomputable def tiltedRx (T : TiltedCircleMode) : ℝ := T.R0 * Real.cos T.φ

noncomputable def tiltedRy (T : TiltedCircleMode) : ℝ := T.R0

theorem tilted_projection_equation (T : TiltedCircleMode) (θ : ℝ)
    (hcos : Real.cos T.φ ≠ 0) :
    ((tiltedRx T * Real.cos θ) / (T.R0 * Real.cos T.φ)) ^ 2 +
      ((tiltedRy T * Real.sin θ) / T.R0) ^ 2 = 1 := by
  unfold tiltedRx tiltedRy
  field_simp [hcos, T.R0_ne]
  have htrig := Real.sin_sq_add_cos_sq θ
  nlinarith

theorem tilted_radius_sq_difference (T : TiltedCircleMode) :
    tiltedRy T ^ 2 - tiltedRx T ^ 2 = T.R0 ^ 2 * Real.sin T.φ ^ 2 := by
  unfold tiltedRx tiltedRy
  have htrig := Real.sin_sq_add_cos_sq T.φ
  nlinarith

noncomputable def ellipticPlaneModeOfTilt (T : TiltedCircleMode) : EllipticPlaneMode :=
  { Rx := tiltedRx T
    Ry := tiltedRy T
    R0 := T.R0
    c := T.c
    R0_ne := T.R0_ne
    c_ne := T.c_ne }

theorem tilted_amp_sq_difference (T : TiltedCircleMode) :
    ampYsq (ellipticPlaneModeOfTilt T) - ampXsq (ellipticPlaneModeOfTilt T) =
      T.c ^ 2 / 4 * Real.sin T.φ ^ 2 := by
  rw [amp_sq_difference]
  have href : refOmegaSq (ellipticPlaneModeOfTilt T) =
      T.c ^ 2 / (4 * T.R0 ^ 2) := by
    simpa [ellipticPlaneModeOfTilt] using refOmegaSq_eq (ellipticPlaneModeOfTilt T)
  rw [href]
  have hrad : (ellipticPlaneModeOfTilt T).Ry ^ 2 -
      (ellipticPlaneModeOfTilt T).Rx ^ 2 = T.R0 ^ 2 * Real.sin T.φ ^ 2 := by
    simpa [ellipticPlaneModeOfTilt, tiltedRx, tiltedRy] using tilted_radius_sq_difference T
  rw [hrad]
  field_simp [T.R0_ne]

theorem zero_tilt_no_radius_difference (T : TiltedCircleMode) (hφ : T.φ = 0) :
    tiltedRy T ^ 2 = tiltedRx T ^ 2 := by
  unfold tiltedRx tiltedRy
  rw [hφ]
  simp

theorem zero_tilt_no_splitting (T : TiltedCircleMode) (hφ : T.φ = 0)
    (l : TwoLevelSpectrum) :
    energyY (weightsFromSquares
      (ampXsq (ellipticPlaneModeOfTilt T))
      (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l =
      energyX (weightsFromSquares
      (ampXsq (ellipticPlaneModeOfTilt T))
      (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l := by
  have hR := zero_tilt_no_radius_difference T hφ
  exact equal_radii_no_splitting (ellipticPlaneModeOfTilt T) hR l

theorem nonzero_tilt_gives_radius_difference (T : TiltedCircleMode)
    (hφ : Real.sin T.φ ≠ 0) :
    tiltedRy T ^ 2 ≠ tiltedRx T ^ 2 := by
  intro h
  have hd : tiltedRy T ^ 2 - tiltedRx T ^ 2 = 0 := sub_eq_zero.mpr h
  rw [tilted_radius_sq_difference] at hd
  have hRpos : T.R0 ^ 2 ≠ 0 := pow_ne_zero 2 T.R0_ne
  have hs2 : Real.sin T.φ ^ 2 = 0 := (mul_eq_zero.mp hd).resolve_left hRpos
  apply hφ
  nlinarith [sq_nonneg (Real.sin T.φ)]

theorem nonzero_tilt_gives_amp_difference (T : TiltedCircleMode)
    (hφ : Real.sin T.φ ≠ 0) :
    ampYsq (ellipticPlaneModeOfTilt T) ≠ ampXsq (ellipticPlaneModeOfTilt T) := by
  have hR := nonzero_tilt_gives_radius_difference T hφ
  exact radius_anisotropy_gives_splitting (ellipticPlaneModeOfTilt T) hR

theorem tilted_gap_ratio_numerator (T : TiltedCircleMode)
    (hden : T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
        ampYsq (ellipticPlaneModeOfTilt T) / 2 ≠ 0)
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
      (T.c ^ 2 / 8 * Real.sin T.φ ^ 2) /
        (T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
          ampYsq (ellipticPlaneModeOfTilt T) / 2) := by
  have h := elliptic_gap_ratio (ellipticPlaneModeOfTilt T) hden l hgap
  have h' :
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
        refOmegaSq (ellipticPlaneModeOfTilt T) *
          ((ellipticPlaneModeOfTilt T).Ry ^ 2 -
            (ellipticPlaneModeOfTilt T).Rx ^ 2) / 2 /
          (T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
            ampYsq (ellipticPlaneModeOfTilt T) / 2) := by
    simpa [ellipticPlaneModeOfTilt] using h
  rw [h']
  have hnum : refOmegaSq (ellipticPlaneModeOfTilt T) *
      ((ellipticPlaneModeOfTilt T).Ry ^ 2 - (ellipticPlaneModeOfTilt T).Rx ^ 2) =
      T.c ^ 2 / 4 * Real.sin T.φ ^ 2 := by
    have hnum0 := tilted_amp_sq_difference T
    rw [amp_sq_difference] at hnum0
    simpa [ellipticPlaneModeOfTilt] using hnum0
  rw [hnum]
  ring

end ProjectionPhysics.TiltedCircleProjection
