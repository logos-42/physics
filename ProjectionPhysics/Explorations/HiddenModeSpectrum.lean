import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.HiddenModeSpectrum

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.VibrationStatistics

structure HiddenMode where
  state : FlowState
  sigma : ℂ
  closure : ClosureFactor state.hiddenPhase sigma

def IsBosonicMode (m : HiddenMode) : Prop := m.sigma = 1

def IsFermionicMode (m : HiddenMode) : Prop := m.sigma = -1

noncomputable def shiftMode (m : HiddenMode) (φ : ℝ) : HiddenMode :=
  { state := shiftPhase m.state φ
    sigma := m.sigma
    closure := shiftPhase_closure m.closure φ }

@[simp] theorem shiftMode_sigma (m : HiddenMode) (φ : ℝ) :
    (shiftMode m φ).sigma = m.sigma := rfl

theorem shiftMode_bosonic {m : HiddenMode} (h : IsBosonicMode m) (φ : ℝ) :
    IsBosonicMode (shiftMode m φ) := by
  simpa [IsBosonicMode] using h

theorem shiftMode_fermionic {m : HiddenMode} (h : IsFermionicMode m) (φ : ℝ) :
    IsFermionicMode (shiftMode m φ) := by
  simpa [IsFermionicMode] using h

structure MassMode where
  hidden : HiddenMode
  mu : ℝ

def massFactorOfMode (m : MassMode) : ℝ := 1 - m.mu

noncomputable def shiftMassMode (m : MassMode) (φ : ℝ) : MassMode :=
  { hidden := shiftMode m.hidden φ, mu := m.mu }

@[simp] theorem shiftMassMode_mu (m : MassMode) (φ : ℝ) :
    (shiftMassMode m φ).mu = m.mu := rfl

@[simp] theorem shiftMassMode_sigma (m : MassMode) (φ : ℝ) :
    (shiftMassMode m φ).hidden.sigma = m.hidden.sigma := rfl

theorem massFactor_shiftMassMode (m : MassMode) (φ : ℝ) :
    massFactorOfMode (shiftMassMode m φ) = massFactorOfMode m := rfl

theorem reverseFlow_hidden_closure (m : HiddenMode) :
    ClosureFactor (reverseFlow m.state).hiddenPhase m.sigma := by
  simpa [reverseFlow] using m.closure

def reverseHiddenMode (m : HiddenMode) : HiddenMode :=
  { state := reverseFlow m.state
    sigma := m.sigma
    closure := reverseFlow_hidden_closure m }

@[simp] theorem reverseHiddenMode_sigma (m : HiddenMode) :
    (reverseHiddenMode m).sigma = m.sigma := rfl

end ProjectionPhysics.HiddenModeSpectrum
