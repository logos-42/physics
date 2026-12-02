import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

import ProjectionPhysics.SpaceLightSpeed
import ProjectionPhysics.PauliMathlib
import ProjectionPhysics.Explorations.VelocityWeightDerivation

namespace ProjectionPhysics.PlaneNormalWeightBridge

open ProjectionPhysics
open ProjectionPhysics.VelocityWeightDerivation

theorem plane_pair_anticommutes :
    PauliMathlib.σ₁ * PauliMathlib.σ₂ + PauliMathlib.σ₂ * PauliMathlib.σ₁ = 0 := by
  exact PauliMathlib.sigma1_sigma2_anticommute

theorem normal_axis_from_plane_pair :
    PauliMathlib.σ₃ = (-Complex.I : ℂ) • (PauliMathlib.σ₁ * PauliMathlib.σ₂) := by
  exact PauliMathlib.sigma3_from_sigma12

theorem plane_normal_algebra_is_existing :
    (PauliMathlib.σ₁ * PauliMathlib.σ₂ + PauliMathlib.σ₂ * PauliMathlib.σ₁ = 0) ∧
    PauliMathlib.σ₃ = (-Complex.I : ℂ) • (PauliMathlib.σ₁ * PauliMathlib.σ₂) := by
  exact ⟨plane_pair_anticommutes, normal_axis_from_plane_pair⟩

theorem equal_velocity_squares_equal_weights {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (hxy : (v.x : ℝ) ^ 2 = (v.y : ℝ) ^ 2) :
    (weightsFromSpaceVelocity hc2 v).wx = (weightsFromSpaceVelocity hc2 v).wy := by
  unfold weightsFromSpaceVelocity
  rw [hxy]

theorem different_velocity_squares_different_weights {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (hxy : (v.x : ℝ) ^ 2 ≠ (v.y : ℝ) ^ 2) :
    (weightsFromSpaceVelocity hc2 v).wx ≠ (weightsFromSpaceVelocity hc2 v).wy := by
  unfold weightsFromSpaceVelocity
  intro h
  have hc2R : (c2 : ℝ) ≠ 0 := intCast_ne_zero hc2
  field_simp [hc2R] at h
  exact hxy h

noncomputable def planeSymmetricVelocity : SpaceVelocity (9 : ℤ) :=
  triDirectionalSpace (9 : ℤ) 2 2 1 (by norm_num)

theorem planeSymmetricVelocity_x_sq_eq_y_sq :
    ((planeSymmetricVelocity.x : ℝ) ^ 2) =
      ((planeSymmetricVelocity.y : ℝ) ^ 2) := by
  norm_num [planeSymmetricVelocity, triDirectionalSpace]

theorem planeSymmetricVelocity_z_sq_ne_x_sq :
    ((planeSymmetricVelocity.z : ℝ) ^ 2) ≠
      ((planeSymmetricVelocity.x : ℝ) ^ 2) := by
  norm_num [planeSymmetricVelocity, triDirectionalSpace]

noncomputable def planeSymmetricWeights : CompactFiberSpectrumValidation.ThreeDirectionWeights :=
  weightsFromSpaceVelocity (c2 := 9) (by norm_num) planeSymmetricVelocity

theorem planeSymmetricWeights_x_eq_y :
    planeSymmetricWeights.wx = planeSymmetricWeights.wy := by
  exact equal_velocity_squares_equal_weights (c2 := 9) (by norm_num)
    planeSymmetricVelocity planeSymmetricVelocity_x_sq_eq_y_sq

theorem planeSymmetricWeights_z_ne_x :
    planeSymmetricWeights.wz ≠ planeSymmetricWeights.wx := by
  unfold planeSymmetricWeights
  intro hw
  have hc2R : ((9 : ℤ) : ℝ) ≠ 0 := by norm_num
  have hz : ((planeSymmetricVelocity.z : ℝ) ^ 2) =
      ((planeSymmetricVelocity.x : ℝ) ^ 2) := by
    unfold weightsFromSpaceVelocity at hw
    field_simp [hc2R] at hw
    exact hw
  exact planeSymmetricVelocity_z_sq_ne_x_sq hz

def NumericalMassRatioFromPlaneNormalBridge : Prop := False

theorem numerical_mass_ratio_not_from_plane_normal_bridge :
    ¬ NumericalMassRatioFromPlaneNormalBridge := by
  intro h
  exact h

end ProjectionPhysics.PlaneNormalWeightBridge
