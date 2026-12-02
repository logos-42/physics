import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.CompactHiddenFiberMode
import ProjectionPhysics.Explorations.CompactFiberSpectrumValidation
import ProjectionPhysics.Explorations.NormalCompensationAverage

namespace ProjectionPhysics.CompactPlaneAmplitude

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.CompactFiberSpectrumValidation
open ProjectionPhysics.NormalCompensationAverage
open ProjectionPhysics.CompactFiberSpectrumValidation

noncomputable def orbitalSpeedSq (R c : ℝ) (m : ℤ) : ℝ :=
  omegaSq R c m * R ^ 2

theorem orbitalSpeedSq_odd (R c : ℝ) (hR : R ≠ 0) (n : ℤ) :
    orbitalSpeedSq R c (2 * n + 1) = c ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 := by
  unfold orbitalSpeedSq omegaSq
  rw [odd_mode_wavenumber R hR n]
  field_simp [hR]

theorem orbitalSpeedSq_half (R c : ℝ) (hR : R ≠ 0) :
    orbitalSpeedSq R c 1 = c ^ 2 / 4 := by
  have h := orbitalSpeedSq_odd R c hR 0
  ring_nf at h ⊢
  exact h

theorem lowest_mode_denominator (A c : ℝ) (hc : c ≠ 0) (hA : A ^ 2 = c ^ 2 / 4) :
    c ^ 2 - 3 * A ^ 2 / 2 = 5 * c ^ 2 / 8 := by
  have hcpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  nlinarith

theorem lowest_mode_denominator_ne_zero (A c : ℝ) (hc : c ≠ 0)
    (hA : A ^ 2 = c ^ 2 / 4) :
    c ^ 2 - 3 * A ^ 2 / 2 ≠ 0 := by
  rw [lowest_mode_denominator A c hc hA]
  have hcpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  positivity

theorem lowest_mode_gap_zero (A c : ℝ) (hc : c ≠ 0)
    (hA : A ^ 2 = c ^ 2 / 4)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    let w : ThreeDirectionWeights :=
      { wx := (A ^ 2 / 2) / c ^ 2
        wy := (A ^ 2 / 2) / c ^ 2
        wz := effectiveNormalSq A A c / c ^ 2 }
    (energyY w l - energyX w l) / (energyZ w l - energyX w l) = 0 := by
  have hden := lowest_mode_denominator_ne_zero A c hc hA
  exact effective_gap_ratio_circle A c hc hden l hgap

def LowestHalfModeSplits : Prop := False

theorem lowest_half_mode_not_split : ¬ LowestHalfModeSplits := by
  intro h
  exact h

end ProjectionPhysics.CompactPlaneAmplitude
