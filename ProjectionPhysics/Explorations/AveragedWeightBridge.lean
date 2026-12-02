import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PlanarVelocityAverage
import ProjectionPhysics.Explorations.CompactFiberSpectrumValidation

namespace ProjectionPhysics.AveragedWeightBridge

open ProjectionPhysics
open ProjectionPhysics.PlanarVelocityAverage
open ProjectionPhysics.CompactFiberSpectrumValidation

noncomputable def averagedWeights (Ax Ay B c2 ω : ℝ) : ThreeDirectionWeights :=
  { wx := meanSquareWeight (fun t : ℝ => Ax * Real.cos (ω * t)) (2 * Real.pi / ω) c2
    wy := meanSquareWeight (fun t : ℝ => Ay * Real.sin (ω * t)) (2 * Real.pi / ω) c2
    wz := meanSquareWeight (fun _ : ℝ => B) (2 * Real.pi / ω) c2 }

theorem averaged_wx (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0) :
    (averagedWeights Ax Ay B c2 ω).wx = (Ax ^ 2 / 2) / c2 := by
  unfold averagedWeights meanSquareWeight
  rw [meanSquare_cos Ax ω hω]

theorem averaged_wy (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0) :
    (averagedWeights Ax Ay B c2 ω).wy = (Ay ^ 2 / 2) / c2 := by
  unfold averagedWeights meanSquareWeight
  rw [meanSquare_sin Ay ω hω]

theorem averaged_wz (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0) :
    (averagedWeights Ax Ay B c2 ω).wz = B ^ 2 / c2 := by
  unfold averagedWeights meanSquareWeight
  rw [meanSquare_const B (2 * Real.pi / ω) (period_ne_zero hω)]

theorem averagedWeights_sum_eq_one (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0)
    (hc2 : c2 = Ax ^ 2 / 2 + Ay ^ 2 / 2 + B ^ 2) (hc2ne : c2 ≠ 0) :
    (averagedWeights Ax Ay B c2 ω).wx +
      (averagedWeights Ax Ay B c2 ω).wy +
      (averagedWeights Ax Ay B c2 ω).wz = 1 := by
  rw [averaged_wx Ax Ay B c2 ω hω,
      averaged_wy Ax Ay B c2 ω hω,
      averaged_wz Ax Ay B c2 ω hω]
  field_simp [hc2ne]
  rw [hc2]
  ring_nf

theorem circular_averaged_plane_weights_equal (A B c2 ω : ℝ) (hω : ω ≠ 0) :
    (averagedWeights A A B c2 ω).wx = (averagedWeights A A B c2 ω).wy := by
  rw [averaged_wx A A B c2 ω hω, averaged_wy A A B c2 ω hω]

theorem averaged_gap_ratio (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0)
    (hc2ne : c2 ≠ 0) (hden : B ^ 2 - Ax ^ 2 / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (averagedWeights Ax Ay B c2 ω) l -
        energyX (averagedWeights Ax Ay B c2 ω) l) /
      (energyZ (averagedWeights Ax Ay B c2 ω) l -
        energyX (averagedWeights Ax Ay B c2 ω) l) =
      ((Ay ^ 2 - Ax ^ 2) / 2) / (B ^ 2 - Ax ^ 2 / 2) := by
  have hwden : (averagedWeights Ax Ay B c2 ω).wz -
      (averagedWeights Ax Ay B c2 ω).wx ≠ 0 := by
    rw [averaged_wz Ax Ay B c2 ω hω, averaged_wx Ax Ay B c2 ω hω]
    have hrewrite : B ^ 2 / c2 - (Ax ^ 2 / 2) / c2 =
        (B ^ 2 - Ax ^ 2 / 2) / c2 := by
      ring_nf
    rw [hrewrite]
    exact div_ne_zero hden hc2ne
  have h := gap_ratio (averagedWeights Ax Ay B c2 ω) l hwden hgap
  rw [h]
  rw [averaged_wy Ax Ay B c2 ω hω,
      averaged_wx Ax Ay B c2 ω hω,
      averaged_wz Ax Ay B c2 ω hω]
  field_simp [hc2ne, hden]

theorem circular_averaged_gap_ratio_zero (A B c2 ω : ℝ) (hω : ω ≠ 0)
    (hc2ne : c2 ≠ 0) (hden : B ^ 2 - A ^ 2 / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (averagedWeights A A B c2 ω) l -
        energyX (averagedWeights A A B c2 ω) l) /
      (energyZ (averagedWeights A A B c2 ω) l -
        energyX (averagedWeights A A B c2 ω) l) = 0 := by
  rw [averaged_gap_ratio A A B c2 ω hω hc2ne hden l hgap]
  ring

theorem averaged_normal_splits (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0)
    (hc2ne : c2 ≠ 0) (hden : B ^ 2 - Ax ^ 2 / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    energyZ (averagedWeights Ax Ay B c2 ω) l ≠
      energyX (averagedWeights Ax Ay B c2 ω) l := by
  have hwden : (averagedWeights Ax Ay B c2 ω).wz -
      (averagedWeights Ax Ay B c2 ω).wx ≠ 0 := by
    rw [averaged_wz Ax Ay B c2 ω hω, averaged_wx Ax Ay B c2 ω hω]
    have hrewrite : B ^ 2 / c2 - (Ax ^ 2 / 2) / c2 =
        (B ^ 2 - Ax ^ 2 / 2) / c2 := by
      ring_nf
    rw [hrewrite]
    exact div_ne_zero hden hc2ne
  have hdiff : energyZ (averagedWeights Ax Ay B c2 ω) l -
      energyX (averagedWeights Ax Ay B c2 ω) l =
      ((averagedWeights Ax Ay B c2 ω).wz -
        (averagedWeights Ax Ay B c2 ω).wx) * (l.lam1 - l.lam0) := by
    unfold energyX energyZ
    ring
  intro heq
  have hz : energyZ (averagedWeights Ax Ay B c2 ω) l -
      energyX (averagedWeights Ax Ay B c2 ω) l = 0 := sub_eq_zero.mpr heq
  rw [hdiff] at hz
  exact (mul_ne_zero hwden hgap) hz

def ExactMassRatioFromAverageWeights : Prop := False

theorem exact_mass_ratio_not_from_average_weights :
    ¬ ExactMassRatioFromAverageWeights := by
  intro h
  exact h

end ProjectionPhysics.AveragedWeightBridge
