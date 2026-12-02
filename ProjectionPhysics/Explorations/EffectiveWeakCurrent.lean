import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.NeutrinoPhenomenology

namespace ProjectionPhysics.EffectiveWeakCurrent

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.NeutrinoPhenomenology

def flowCurrent (s : FlowState) (t x : ℤ) : ℝ :=
  chargeSeed s t x

def effectiveLDensity (g : ℝ) (a b : FlowState) (t x : ℤ) : ℝ :=
  g * flowCurrent a t x * flowCurrent b t x

@[simp] theorem effectiveLDensity_zero_coupling (a b : FlowState) (t x : ℤ) :
    effectiveLDensity 0 a b t x = 0 := by
  simp [effectiveLDensity]

theorem effectiveLDensity_reverse_right (g : ℝ) (a b : FlowState) (t x : ℤ) :
    effectiveLDensity g a (reverseFlow b) t x = -effectiveLDensity g a b t x := by
  unfold effectiveLDensity flowCurrent
  rw [chargeSeed_reverse]
  ring

theorem effectiveLDensity_reverse_left (g : ℝ) (a b : FlowState) (t x : ℤ) :
    effectiveLDensity g (reverseFlow a) b t x = -effectiveLDensity g a b t x := by
  unfold effectiveLDensity flowCurrent
  rw [chargeSeed_reverse]
  ring

theorem effectiveLDensity_reverse_both (g : ℝ) (a b : FlowState) (t x : ℤ) :
    effectiveLDensity g (reverseFlow a) (reverseFlow b) t x =
      effectiveLDensity g a b t x := by
  unfold effectiveLDensity flowCurrent
  rw [chargeSeed_reverse, chargeSeed_reverse]
  ring

theorem effectiveLDensity_zero_of_neutral_right {b : FlowState}
    (hb : NeutralAt b t x) (g : ℝ) (a : FlowState) :
    effectiveLDensity g a b t x = 0 := by
  have hb' : flowCurrent b t x = 0 := by
    simpa [flowCurrent, NeutralAt] using hb
  unfold effectiveLDensity
  rw [hb']
  ring

theorem nuL_vertex : weakAllowed nuL := weakAllowed_nuL
theorem antiNuR_vertex : weakAllowed antiNuR := weakAllowed_antiNuR
theorem nuR_no_vertex : ¬ weakAllowed nuR := not_weakAllowed_nuR
theorem antiNuL_no_vertex : ¬ weakAllowed antiNuL := not_weakAllowed_antiNuL

def FullWeakLagrangianFromEffectiveCurrent : Prop := False

theorem full_weak_lagrangian_not_from_effective_current :
    ¬ FullWeakLagrangianFromEffectiveCurrent := by
  intro h
  exact h

end ProjectionPhysics.EffectiveWeakCurrent
