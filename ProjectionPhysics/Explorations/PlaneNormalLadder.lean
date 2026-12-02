import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

import ProjectionPhysics.SpaceLightSpeed
import ProjectionPhysics.PauliMathlib
import ProjectionPhysics.Explorations.VelocityWeightDerivation
import ProjectionPhysics.Explorations.PlaneNormalWeightBridge

namespace ProjectionPhysics.PlaneNormalLadder

open ProjectionPhysics
open ProjectionPhysics.VelocityWeightDerivation
open ProjectionPhysics.PlaneNormalWeightBridge
open ProjectionPhysics.CompactFiberSpectrumValidation

def swapPlaneXY {c2 : ℤ} (v : SpaceVelocity c2) : SpaceVelocity c2 :=
  { x := v.y
    y := v.x
    z := v.z
    speed_squared := by
      calc
        v.y * v.y + v.x * v.x + v.z * v.z
            = v.x * v.x + v.y * v.y + v.z * v.z := by ring
        _ = c2 := v.speed_squared }

theorem swapPlaneXY_involutive {c2 : ℤ} (v : SpaceVelocity c2) :
    swapPlaneXY (swapPlaneXY v) = v := by
  cases v
  simp [swapPlaneXY]

theorem weights_swapPlaneXY {c2 : ℤ} (hc2 : c2 ≠ 0) (v : SpaceVelocity c2) :
    weightsFromSpaceVelocity hc2 (swapPlaneXY v) =
      { wx := (weightsFromSpaceVelocity hc2 v).wy
        wy := (weightsFromSpaceVelocity hc2 v).wx
        wz := (weightsFromSpaceVelocity hc2 v).wz } := by
  rfl

theorem energyX_swapPlaneXY_eq_energyY {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum) :
    energyX (weightsFromSpaceVelocity hc2 (swapPlaneXY v)) l =
      energyY (weightsFromSpaceVelocity hc2 v) l := by
  rw [weights_swapPlaneXY]
  unfold energyX energyY
  ring

theorem energyY_swapPlaneXY_eq_energyX {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum) :
    energyY (weightsFromSpaceVelocity hc2 (swapPlaneXY v)) l =
      energyX (weightsFromSpaceVelocity hc2 v) l := by
  rw [weights_swapPlaneXY]
  unfold energyX energyY
  ring

theorem sigma3_ne_sigma1 : PauliMathlib.σ₃ ≠ PauliMathlib.σ₁ := by
  intro h
  have h00 := congrArg (fun M : PauliMathlib.Mat2C => M 0 0) h
  norm_num [PauliMathlib.σ₃, PauliMathlib.σ₁] at h00

theorem sigma3_ne_sigma2 : PauliMathlib.σ₃ ≠ PauliMathlib.σ₂ := by
  intro h
  have h00 := congrArg (fun M : PauliMathlib.Mat2C => M 0 0) h
  norm_num [PauliMathlib.σ₃, PauliMathlib.σ₂] at h00

theorem normal_axis_clifford_signature :
    PauliMathlib.σ₃ ≠ PauliMathlib.σ₁ ∧
    PauliMathlib.σ₃ ≠ PauliMathlib.σ₂ ∧
    PauliMathlib.σ₃ = (-Complex.I : ℂ) • (PauliMathlib.σ₁ * PauliMathlib.σ₂) := by
  exact ⟨sigma3_ne_sigma1, sigma3_ne_sigma2, PauliMathlib.sigma3_from_sigma12⟩

inductive PlaneNormalDirection where
  | planeX
  | planeY
  | normal
  deriving DecidableEq

instance : Fintype PlaneNormalDirection where
  elems := { .planeX, .planeY, .normal }
  complete := by
    intro d
    cases d <;> simp

def energyAt (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) :
    PlaneNormalDirection → ℝ
  | .planeX => energyX w l
  | .planeY => energyY w l
  | .normal => energyZ w l

theorem energyAt_planeX (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) :
    energyAt w l .planeX = energyX w l := rfl

theorem energyAt_planeY (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) :
    energyAt w l .planeY = energyY w l := rfl

theorem energyAt_normal (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) :
    energyAt w l .normal = energyZ w l := rfl

theorem plane_directions_degenerate {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum)
    (hxy : (v.x : ℝ) ^ 2 = (v.y : ℝ) ^ 2) :
    energyAt (weightsFromSpaceVelocity hc2 v) l .planeX =
      energyAt (weightsFromSpaceVelocity hc2 v) l .planeY := by
  change energyX (weightsFromSpaceVelocity hc2 v) l =
    energyY (weightsFromSpaceVelocity hc2 v) l
  exact (equal_velocity_squares_give_equal_energies hc2 v l hxy).symm

theorem normal_direction_splits {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum)
    (hzx : (v.z : ℝ) ^ 2 - (v.x : ℝ) ^ 2 ≠ 0)
    (hgap : l.lam1 - l.lam0 ≠ 0) :
    energyAt (weightsFromSpaceVelocity hc2 v) l .normal ≠
      energyAt (weightsFromSpaceVelocity hc2 v) l .planeX := by
  let w := weightsFromSpaceVelocity hc2 v
  have hc2R : (c2 : ℝ) ≠ 0 := intCast_ne_zero hc2
  have hden : w.wz - w.wx ≠ 0 := by
    dsimp [w]
    rw [weight_z_sub_x hc2 v]
    exact div_ne_zero hzx hc2R
  have hdiff_formula : energyZ w l - energyX w l =
      (w.wz - w.wx) * (l.lam1 - l.lam0) := by
    unfold energyX energyZ
    ring
  intro heq
  have hzero : energyZ w l - energyX w l = 0 := sub_eq_zero.mpr heq
  rw [hdiff_formula] at hzero
  exact (mul_ne_zero hden hgap) hzero

def NumericalFlavourMappingFromPlaneNormal : Prop := False

theorem numerical_flavour_mapping_not_from_plane_normal :
    ¬ NumericalFlavourMappingFromPlaneNormal := by
  intro h
  exact h

end ProjectionPhysics.PlaneNormalLadder
