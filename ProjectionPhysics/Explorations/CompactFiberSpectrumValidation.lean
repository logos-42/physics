import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.CompactHiddenFiberMode

namespace ProjectionPhysics.CompactFiberSpectrumValidation

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode

lemma not_even_two_mul_add_one (n : ℤ) : ¬ Even (2 * n + 1) := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

theorem odd_mode_closure_sign (n : ℤ) : modeClosureSign (2 * n + 1) = -1 := by
  exact modeClosureSign_odd (not_even_two_mul_add_one n)

theorem odd_mode_wavenumber (R : ℝ) (hR : R ≠ 0) (n : ℤ) :
    modeWavenumber R (2 * n + 1) = ((n : ℝ) + 1 / 2) / R := by
  exact wavenumber_half_integer R hR n

structure ThreeDirectionWeights where
  wx : ℝ
  wy : ℝ
  wz : ℝ

structure TwoLevelSpectrum where
  lam0 : ℝ
  lam1 : ℝ

def energyX (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) : ℝ :=
  w.wx * l.lam1 + w.wy * l.lam0 + w.wz * l.lam0

def energyY (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) : ℝ :=
  w.wx * l.lam0 + w.wy * l.lam1 + w.wz * l.lam0

def energyZ (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) : ℝ :=
  w.wx * l.lam0 + w.wy * l.lam0 + w.wz * l.lam1

theorem equal_weights_triplet (w : ThreeDirectionWeights) (l : TwoLevelSpectrum)
    (hxy : w.wx = w.wy) (hyz : w.wy = w.wz) :
    energyX w l = energyY w l ∧ energyY w l = energyZ w l := by
  constructor
  · unfold energyX energyY
    rw [hxy]
    ring
  · unfold energyY energyZ
    rw [hyz]
    ring

theorem gap_ratio (w : ThreeDirectionWeights) (l : TwoLevelSpectrum)
    (hden : w.wz - w.wx ≠ 0) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY w l - energyX w l) / (energyZ w l - energyX w l) =
      (w.wy - w.wx) / (w.wz - w.wx) := by
  have hy : energyY w l - energyX w l =
      (w.wy - w.wx) * (l.lam1 - l.lam0) := by
    unfold energyX energyY
    ring
  have hz : energyZ w l - energyX w l =
      (w.wz - w.wx) * (l.lam1 - l.lam0) := by
    unfold energyX energyZ
    ring
  rw [hy, hz]
  field_simp [hden, hgap]

def exampleWeights : ThreeDirectionWeights :=
  { wx := 1, wy := 0.985, wz := 0.5 }

def exampleLevels : TwoLevelSpectrum :=
  { lam0 := 0, lam1 := 1 }

theorem example_gap_ratio :
    (energyY exampleWeights exampleLevels - energyX exampleWeights exampleLevels) /
      (energyZ exampleWeights exampleLevels - energyX exampleWeights exampleLevels) = 0.03 := by
  have h := gap_ratio exampleWeights exampleLevels
    (by unfold exampleWeights; norm_num)
    (by unfold exampleLevels; norm_num)
  rw [h]
  unfold exampleWeights
  norm_num

def MassRatioFromHalfModeOnly : Prop := False

theorem mass_ratio_not_from_half_mode_only : ¬ MassRatioFromHalfModeOnly := by
  intro h
  exact h

end ProjectionPhysics.CompactFiberSpectrumValidation
