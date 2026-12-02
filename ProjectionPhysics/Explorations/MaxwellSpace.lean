import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ProjectionPhysics

abbrev SpaceField : Type := ℤ → ℤ → ℝ

def Dt (C : SpaceField) (t x : ℤ) : ℝ :=
  C (t + 1) x - C t x

def Dx (C : SpaceField) (t x : ℤ) : ℝ :=
  C t (x + 1) - C t x

def E_of (C : SpaceField) : SpaceField :=
  fun t x => -Dt C t x

def B_of (C : SpaceField) : SpaceField :=
  fun t x => Dx C t x

theorem dtx_commute (C : SpaceField) (t x : ℤ) :
    Dt (Dx C) t x = Dx (Dt C) t x := by
  unfold Dt Dx
  ring

theorem faraday_automatic (C : SpaceField) (t x : ℤ) :
    Dt (B_of C) t x = -Dx (E_of C) t x := by
  unfold E_of B_of
  unfold Dt Dx
  ring

theorem ampere_iff_wave_equation (C : SpaceField) (c : ℝ) (t x : ℤ) :
    Dt (E_of C) t x = -c ^ 2 * Dx (B_of C) t x ↔
    Dt (Dt C) t x = c ^ 2 * Dx (Dx C) t x := by
  unfold E_of B_of
  constructor
  · intro h
    unfold Dt at h ⊢
    ring_nf at h ⊢
    linarith
  · intro h
    unfold Dt at h ⊢
    ring_nf at h ⊢
    linarith

theorem em_fields_are_space_kinematics (C : SpaceField) (t x : ℤ) :
    E_of C t x = -(Dt C t x) ∧ B_of C t x = Dx C t x := by
  unfold E_of B_of
  constructor <;> rfl

theorem source_drives_space_flow (C J : SpaceField) (c : ℝ) (t x : ℤ) :
    Dt (E_of C) t x = -c ^ 2 * Dx (B_of C) t x - J t x ↔
    Dt (Dt C) t x = c ^ 2 * Dx (Dx C) t x + J t x := by
  unfold E_of B_of
  constructor
  · intro h
    unfold Dt at h ⊢
    ring_nf at h ⊢
    linarith
  · intro h
    unfold Dt at h ⊢
    ring_nf at h ⊢
    linarith

end ProjectionPhysics
