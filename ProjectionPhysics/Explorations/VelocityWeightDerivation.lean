import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.SpaceLightSpeed
import ProjectionPhysics.Explorations.CompactFiberSpectrumValidation

namespace ProjectionPhysics.VelocityWeightDerivation

open ProjectionPhysics
open ProjectionPhysics.CompactFiberSpectrumValidation

lemma intCast_ne_zero {c2 : ℤ} (hc2 : c2 ≠ 0) : (c2 : ℝ) ≠ 0 := by
  exact_mod_cast hc2

lemma speed_squared_real {c2 : ℤ} (v : SpaceVelocity c2) :
    (v.x : ℝ) ^ 2 + (v.y : ℝ) ^ 2 + (v.z : ℝ) ^ 2 = (c2 : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) v.speed_squared
  norm_num at h
  simpa [pow_two] using h

noncomputable def weightsFromSpaceVelocity {c2 : ℤ} (_hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) : ThreeDirectionWeights :=
  { wx := (v.x : ℝ) ^ 2 / (c2 : ℝ)
    wy := (v.y : ℝ) ^ 2 / (c2 : ℝ)
    wz := (v.z : ℝ) ^ 2 / (c2 : ℝ) }

theorem weightsFromSpaceVelocity_sum {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) :
    (weightsFromSpaceVelocity hc2 v).wx +
      (weightsFromSpaceVelocity hc2 v).wy +
      (weightsFromSpaceVelocity hc2 v).wz = 1 := by
  unfold weightsFromSpaceVelocity
  have hc2R : (c2 : ℝ) ≠ 0 := intCast_ne_zero hc2
  have hsum := speed_squared_real v
  field_simp [hc2R]
  exact hsum

theorem weightsFromSpaceVelocity_nonneg {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) :
    0 ≤ (weightsFromSpaceVelocity hc2 v).wx ∧
    0 ≤ (weightsFromSpaceVelocity hc2 v).wy ∧
    0 ≤ (weightsFromSpaceVelocity hc2 v).wz := by
  unfold weightsFromSpaceVelocity
  have hsum := speed_squared_real v
  have hc2R_nonneg : 0 ≤ (c2 : ℝ) := by
    rw [← hsum]
    nlinarith [sq_nonneg (v.x : ℝ), sq_nonneg (v.y : ℝ), sq_nonneg (v.z : ℝ)]
  constructor
  · exact div_nonneg (sq_nonneg (v.x : ℝ)) hc2R_nonneg
  constructor
  · exact div_nonneg (sq_nonneg (v.y : ℝ)) hc2R_nonneg
  · exact div_nonneg (sq_nonneg (v.z : ℝ)) hc2R_nonneg

lemma weight_z_sub_x {c2 : ℤ} (hc2 : c2 ≠ 0) (v : SpaceVelocity c2) :
    (weightsFromSpaceVelocity hc2 v).wz - (weightsFromSpaceVelocity hc2 v).wx =
      ((v.z : ℝ) ^ 2 - (v.x : ℝ) ^ 2) / (c2 : ℝ) := by
  unfold weightsFromSpaceVelocity
  ring

lemma weight_y_sub_x {c2 : ℤ} (hc2 : c2 ≠ 0) (v : SpaceVelocity c2) :
    (weightsFromSpaceVelocity hc2 v).wy - (weightsFromSpaceVelocity hc2 v).wx =
      ((v.y : ℝ) ^ 2 - (v.x : ℝ) ^ 2) / (c2 : ℝ) := by
  unfold weightsFromSpaceVelocity
  ring

theorem velocity_gap_ratio {c2 : ℤ} (hc2 : c2 ≠ 0) (v : SpaceVelocity c2)
    (l : TwoLevelSpectrum)
    (hzx : (v.z : ℝ) ^ 2 - (v.x : ℝ) ^ 2 ≠ 0)
    (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (weightsFromSpaceVelocity hc2 v) l -
        energyX (weightsFromSpaceVelocity hc2 v) l) /
      (energyZ (weightsFromSpaceVelocity hc2 v) l -
        energyX (weightsFromSpaceVelocity hc2 v) l) =
      ((v.y : ℝ) ^ 2 - (v.x : ℝ) ^ 2) /
        ((v.z : ℝ) ^ 2 - (v.x : ℝ) ^ 2) := by
  have hc2R : (c2 : ℝ) ≠ 0 := intCast_ne_zero hc2
  have hden : (weightsFromSpaceVelocity hc2 v).wz -
      (weightsFromSpaceVelocity hc2 v).wx ≠ 0 := by
    rw [weight_z_sub_x hc2 v]
    exact div_ne_zero hzx hc2R
  have h := gap_ratio (weightsFromSpaceVelocity hc2 v) l hden hgap
  rw [h]
  rw [weight_y_sub_x hc2 v, weight_z_sub_x hc2 v]
  field_simp [hc2R]

theorem equal_velocity_squares_give_equal_energies {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum)
    (hxy : (v.x : ℝ) ^ 2 = (v.y : ℝ) ^ 2) :
    energyY (weightsFromSpaceVelocity hc2 v) l =
      energyX (weightsFromSpaceVelocity hc2 v) l := by
  have hc2R : (c2 : ℝ) ≠ 0 := intCast_ne_zero hc2
  unfold energyX energyY weightsFromSpaceVelocity
  rw [hxy]
  field_simp [hc2R]
  ring

theorem equal_velocity_squares_triplet {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum)
    (hxy : (v.x : ℝ) ^ 2 = (v.y : ℝ) ^ 2)
    (hyz : (v.y : ℝ) ^ 2 = (v.z : ℝ) ^ 2) :
    energyX (weightsFromSpaceVelocity hc2 v) l =
        energyY (weightsFromSpaceVelocity hc2 v) l ∧
      energyY (weightsFromSpaceVelocity hc2 v) l =
        energyZ (weightsFromSpaceVelocity hc2 v) l := by
  have hc2R : (c2 : ℝ) ≠ 0 := intCast_ne_zero hc2
  have hwxwy : (weightsFromSpaceVelocity hc2 v).wx =
      (weightsFromSpaceVelocity hc2 v).wy := by
    unfold weightsFromSpaceVelocity
    rw [hxy]
  have hwywz : (weightsFromSpaceVelocity hc2 v).wy =
      (weightsFromSpaceVelocity hc2 v).wz := by
    unfold weightsFromSpaceVelocity
    rw [hyz]
  exact equal_weights_triplet (weightsFromSpaceVelocity hc2 v) l hwxwy hwywz

end ProjectionPhysics.VelocityWeightDerivation
