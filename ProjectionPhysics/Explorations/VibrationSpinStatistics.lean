import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.VibrationSpinStatistics

open ProjectionPhysics.VibrationStatistics

def IsRotationPhase (g : ℝ → ℂ) : Prop :=
  g 0 = 1 ∧ ∀ a b : ℝ, g (a + b) = g a * g b

theorem sq_one_two_values (σ : ℂ) (h : σ * σ = 1) : σ = 1 ∨ σ = -1 := by
  have hfac : (σ - 1) * (σ + 1) = 0 := by
    have : (σ - 1) * (σ + 1) = σ * σ - 1 := by ring
    rw [this, h]; ring
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    calc σ = σ - 1 + 1 := by ring
      _ = 0 + 1 := by rw [h1]
      _ = 1 := by ring
  · right
    calc σ = σ + 1 - 1 := by ring
      _ = 0 - 1 := by rw [h2]
      _ = -1 := by ring

theorem closure_phase_sq_one (g : ℝ → ℂ) (hg : IsRotationPhase g)
    (h4 : g (4 * Real.pi) = 1) :
    g (2 * Real.pi) * g (2 * Real.pi) = 1 := by
  have h := hg.2 (2 * Real.pi) (2 * Real.pi)
  have harith : 2 * Real.pi + 2 * Real.pi = 4 * Real.pi := by ring
  rw [harith, h4] at h
  exact h.symm

theorem closure_phase_two_values (g : ℝ → ℂ) (hg : IsRotationPhase g)
    (h4 : g (4 * Real.pi) = 1) :
    g (2 * Real.pi) = 1 ∨ g (2 * Real.pi) = -1 :=
  sq_one_two_values _ (closure_phase_sq_one g hg h4)

theorem bosonic_descends (g : ℝ → ℂ) (hg : IsRotationPhase g)
    (h : g (2 * Real.pi) = 1) :
    ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ := by
  intro θ
  have hh := hg.2 θ (2 * Real.pi)
  rw [hh, h, mul_one]

theorem fermionic_double_valued (g : ℝ → ℂ) (hg : IsRotationPhase g)
    (h : g (2 * Real.pi) = -1) :
    (∀ θ : ℝ, g (θ + 2 * Real.pi) = -g θ) ∧ (∀ θ : ℝ, g (θ + 4 * Real.pi) = g θ) := by
  have h4 : g (4 * Real.pi) = 1 := by
    have hh := hg.2 (2 * Real.pi) (2 * Real.pi)
    have harith : 2 * Real.pi + 2 * Real.pi = 4 * Real.pi := by ring
    rw [harith] at hh
    rw [hh, h]; ring
  constructor
  · intro θ
    have hh := hg.2 θ (2 * Real.pi)
    rw [hh, h]; ring
  · intro θ
    have hh := hg.2 θ (4 * Real.pi)
    rw [hh, h4, mul_one]

theorem closure_factor_two_values (f : ℝ → ℂ) (σ : ℂ) (h : ClosureFactor f σ)
    (h4 : ∀ θ : ℝ, f (θ + 4 * Real.pi) = f θ) (θ₀ : ℝ) (hne : f θ₀ ≠ 0) :
    σ = 1 ∨ σ = -1 := by
  have h2 := closure_two_turns f σ h θ₀
  rw [h4 θ₀] at h2
  have htmp : (σ * σ) * f θ₀ = f θ₀ := h2.symm
  have hz : (σ * σ - 1) * f θ₀ = 0 := by
    rw [sub_mul, one_mul, htmp]; ring
  have hss : σ * σ - 1 = 0 := (mul_eq_zero.mp hz).resolve_right hne
  exact sq_one_two_values σ (sub_eq_zero.mp hss)

theorem rotation_phase_gives_closure (f g : ℝ → ℂ) (hg : IsRotationPhase g)
    (hf : ∀ θ : ℝ, f θ = g θ * f 0) :
    ClosureFactor f (g (2 * Real.pi)) := by
  intro θ
  have h1 : f (θ + 2 * Real.pi) = g (θ + 2 * Real.pi) * f 0 := hf _
  have h2 : g (θ + 2 * Real.pi) = g θ * g (2 * Real.pi) := hg.2 θ (2 * Real.pi)
  rw [h1, h2, hf θ]
  ring

end ProjectionPhysics.VibrationSpinStatistics
