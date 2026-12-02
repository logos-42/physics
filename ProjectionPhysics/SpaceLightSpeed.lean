import ProjectionPhysics.Archive.Clifford
import ProjectionPhysics.Archive.MinimalCore

namespace ProjectionPhysics

structure SpaceVelocity (c2 : Int) where
  x : Int
  y : Int
  z : Int
  speed_squared : x * x + y * y + z * z = c2

theorem light_speed_is_universal_space_property
    (c2 : Int) (v w : SpaceVelocity c2) :
    v.x * v.x + v.y * v.y + v.z * v.z =
      w.x * w.x + w.y * w.y + w.z * w.z := by
  calc
    v.x * v.x + v.y * v.y + v.z * v.z = c2 := v.speed_squared
    _ = w.x * w.x + w.y * w.y + w.z * w.z := w.speed_squared.symm

def xDirectionalSpace (c : Int) : SpaceVelocity (c * c) :=
  ⟨c, 0, 0, by omega⟩

def triDirectionalSpace (c2 a b c : Int) (h : a * a + b * b + c * c = c2) :
    SpaceVelocity c2 :=
  ⟨a, b, c, h⟩

theorem tri_directional_space_has_universal_speed
    (c2 a b c : Int) (h : a * a + b * b + c * c = c2)
    (v _w : SpaceVelocity c2) :
    a * a + b * b + c * c =
      v.x * v.x + v.y * v.y + v.z * v.z := by
  calc
    a * a + b * b + c * c = c2 := h
    _ = v.x * v.x + v.y * v.y + v.z * v.z := v.speed_squared.symm

structure RelativeMotion where
  x : Int
  y : Int
  z : Int

theorem RelativeMotion.ext {r s : RelativeMotion}
    (hx : r.x = s.x) (hy : r.y = s.y) (hz : r.z = s.z) : r = s := by
  cases r
  cases s
  cases hx
  cases hy
  cases hz
  rfl

def relativeMotionZero : RelativeMotion := ⟨0, 0, 0⟩

instance : Sub RelativeMotion :=
  ⟨fun r s => ⟨r.x - s.x, r.y - s.y, r.z - s.z⟩⟩

@[simp] theorem RelativeMotion.sub_x (r s : RelativeMotion) :
    (r - s).x = r.x - s.x := rfl
@[simp] theorem RelativeMotion.sub_y (r s : RelativeMotion) :
    (r - s).y = r.y - s.y := rfl
@[simp] theorem RelativeMotion.sub_z (r s : RelativeMotion) :
    (r - s).z = r.z - s.z := rfl

def IsComoving (r : RelativeMotion) : Prop := r = relativeMotionZero

structure MatterState (c2 : Int) where
  space : SpaceVelocity c2
  relative : RelativeMotion
  spin : Int

def anchorMassOf (s : MatterState c2) : Nat :=
  Int.natAbs s.spin + Int.natAbs s.relative.x +
    Int.natAbs s.relative.y + Int.natAbs s.relative.z

theorem anchor_mass_zero_of_photon (s : MatterState c2)
    (hspin : s.spin = 0) (hrel : IsComoving s.relative) :
    anchorMassOf s = 0 := by
  rw [anchorMassOf, hspin]
  rw [hrel]
  simp [relativeMotionZero]

theorem photon_anchor_zero_example :
    anchorMassOf ({ space := xDirectionalSpace 1, relative := relativeMotionZero,
                    spin := 0 } : MatterState 1) = 0 := by
  simp [anchorMassOf, relativeMotionZero]

theorem anchor_mass_positive_of_internal_motion
    (s : MatterState c2) (hspin : s.spin ≠ 0) :
    0 < anchorMassOf s := by
  unfold anchorMassOf
  have h : 0 < Int.natAbs s.spin := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hspin)
  omega

theorem electron_anchor_positive :
    0 < anchorMassOf ({ space := xDirectionalSpace 1, relative := relativeMotionZero,
                        spin := 1 } : MatterState 1) := by
  apply anchor_mass_positive_of_internal_motion
  native_decide

theorem anchor_mass_positive_of_relative_motion
    (s : MatterState c2) (hrel : s.relative ≠ relativeMotionZero) :
    0 < anchorMassOf s := by
  unfold anchorMassOf
  by_cases hx : s.relative.x = 0
  · by_cases hy : s.relative.y = 0
    · by_cases hz : s.relative.z = 0
      · exfalso
        apply hrel
        apply RelativeMotion.ext <;> assumption
      · have hp : 0 < Int.natAbs s.relative.z :=
          Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz)
        omega
    · have hp : 0 < Int.natAbs s.relative.y :=
        Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy)
      omega
  · have hp : 0 < Int.natAbs s.relative.x :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
    omega

structure MotionDirection where
  x : Int
  y : Int
  z : Int

def mat2Scalar (z : ℂ) (M : Mat2) : Mat2 :=
  ⟨z * M.a, z * M.b, z * M.c, z * M.d⟩

def intC (n : Int) : ℂ :=
  ⟨n, 0⟩

def directionalSpin (n : MotionDirection) : Mat2 :=
  mat2Scalar (intC n.x) σ₁ + mat2Scalar (intC n.y) σ₂ + mat2Scalar (intC n.z) σ₃

theorem planar_directions_anticommute :
    matMul σ₁ σ₂ + matMul σ₂ σ₁ = 0 :=
  sigma1_sigma2_anticommute

theorem normal_direction_emerges_from_plane :
    σ₃ = matMul (scalar2 cI) (matMul σ₁ σ₂) :=
  sigma3_from_sigma1_sigma2

theorem planar_motion_products_give_i :
    matMul (matMul σ₁ σ₂) (matMul σ₁ σ₂) = -1 :=
  i_emerges_from_clifford

def planarOnlyMotion (nx ny : Int) : MotionDirection :=
  ⟨nx, ny, 0⟩

theorem photon_direction_has_no_normal_component (nx ny : Int) :
    (planarOnlyMotion nx ny).z = 0 := by
  rfl

theorem x_motion_spin_is_sigma1 :
    directionalSpin ⟨1, 0, 0⟩ = σ₁ := by
  unfold directionalSpin mat2Scalar intC
  apply Mat2.ext <;> apply ℂ.ext <;>
    simp [σ₁, σ₂, σ₃, cI, ℂ.mul_re, ℂ.mul_im,
      ℂ.ofNat0_re, ℂ.ofNat0_im, ℂ.ofNat1_re, ℂ.ofNat1_im] <;> omega

def motionSpinFlow (n : MotionDirection) (ψ : Spinor) : Spinor :=
  matMulSpinor (directionalSpin n) ψ

theorem x_motion_spin_flow_nonzero (ψ : Spinor) (hψ : ψ ≠ 0) :
    motionSpinFlow ⟨1, 0, 0⟩ ψ ≠ 0 := by
  unfold motionSpinFlow
  rw [x_motion_spin_is_sigma1]
  exact spin_flow_sigma1_nonzero_of_spinor_nonzero ψ hψ

def triUnitMotion : MotionDirection :=
  ⟨1, 1, 1⟩

theorem tri_direction_triplet_mass_connection :
    pureGlueMassSquared (minimalTripletGlueball ⟨1⟩ ⟨1⟩ ⟨1⟩) = 3 :=
  triplet_unit_mode_mass_squared_is_three

theorem tri_unit_motion_speed_squared_is_three :
    (triUnitMotion.x) * (triUnitMotion.x) +
    (triUnitMotion.y) * (triUnitMotion.y) +
    (triUnitMotion.z) * (triUnitMotion.z) = 3 := by
  native_decide

theorem three_direction_three_glueball_bridge :
    ((triUnitMotion.x) * (triUnitMotion.x) +
     (triUnitMotion.y) * (triUnitMotion.y) +
     (triUnitMotion.z) * (triUnitMotion.z) = 3) ∧
    (pureGlueMassSquared (minimalTripletGlueball ⟨1⟩ ⟨1⟩ ⟨1⟩) = 3) := by
  constructor
  · exact tri_unit_motion_speed_squared_is_three
  · exact tri_direction_triplet_mass_connection

structure Observer where
  relative : RelativeMotion

def IsInertialFrame (o : Observer) : Prop :=
  o.relative = relativeMotionZero

def observedPhotonVelocity (o : Observer) : RelativeMotion :=
  relativeMotionZero - o.relative

theorem observedPhotonVelocity_x (o : Observer) :
    (observedPhotonVelocity o).x = 0 - o.relative.x := by
  simp [observedPhotonVelocity, relativeMotionZero]

theorem observedPhotonVelocity_y (o : Observer) :
    (observedPhotonVelocity o).y = 0 - o.relative.y := by
  simp [observedPhotonVelocity, relativeMotionZero]

theorem observedPhotonVelocity_z (o : Observer) :
    (observedPhotonVelocity o).z = 0 - o.relative.z := by
  simp [observedPhotonVelocity, relativeMotionZero]

theorem light_speed_invariance_comoving_observer
    (o : Observer) (h : IsInertialFrame o) :
    observedPhotonVelocity o = relativeMotionZero := by
  unfold observedPhotonVelocity IsInertialFrame at *
  rw [h]
  apply RelativeMotion.ext <;> simp [relativeMotionZero]

theorem non_inertial_observer_sees_photon_motion
    (o : Observer) (h : o.relative ≠ relativeMotionZero) :
    observedPhotonVelocity o ≠ relativeMotionZero := by
  unfold observedPhotonVelocity
  intro hz
  apply h
  apply RelativeMotion.ext
  · have hx := congrArg RelativeMotion.x hz
    change relativeMotionZero.x - o.relative.x = relativeMotionZero.x at hx
    have hx0 : relativeMotionZero.x = 0 := rfl
    rw [hx0] at hx
    omega
  · have hy := congrArg RelativeMotion.y hz
    change relativeMotionZero.y - o.relative.y = relativeMotionZero.y at hy
    have hy0 : relativeMotionZero.y = 0 := rfl
    rw [hy0] at hy
    omega
  · have hz2 := congrArg RelativeMotion.z hz
    change relativeMotionZero.z - o.relative.z = relativeMotionZero.z at hz2
    have hz0 : relativeMotionZero.z = 0 := rfl
    rw [hz0] at hz2
    omega

def IsUniformSpaceFlow (c2 : Int) : Prop :=
  ∀ v w : SpaceVelocity c2,
    v.x * v.x + v.y * v.y + v.z * v.z =
      w.x * w.x + w.y * w.y + w.z * w.z

theorem uniform_flow_iff_light_speed_universal (c2 : Int) :
    IsUniformSpaceFlow c2 ↔
    ∀ v w : SpaceVelocity c2,
      v.x * v.x + v.y * v.y + v.z * v.z =
        w.x * w.x + w.y * w.y + w.z * w.z := by
  rfl

end ProjectionPhysics
