import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.VibrationClosure

open ProjectionPhysics.VibrationStatistics

noncomputable def phaseAdvance (Δ : ℝ) : ℂ := Complex.exp (Δ * Complex.I)

theorem winding_index_integer (Δ : ℝ) (h : phaseAdvance Δ = 1) :
    ∃ n : ℤ, Δ = n * (2 * Real.pi) := by
  have hx : Complex.exp ((Δ : ℂ) * Complex.I) = 1 := by simpa [phaseAdvance] using h
  rcases (Complex.exp_eq_one_iff.mp hx) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hn' : (Δ : ℂ) * Complex.I = ((n : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
    rw [hn]; ring
  have hΔ : (Δ : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) :=
    mul_right_cancel₀ Complex.I_ne_zero hn'
  have hΔ' : (Δ : ℂ) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hΔ]; push_cast; ring
  exact Complex.ofReal_injective hΔ'

theorem int_mul_two_pi_is_closed (n : ℤ) :
    phaseAdvance (n * (2 * Real.pi)) = 1 := by
  have : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
      (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp only [phaseAdvance]
  rw [← this]
  exact Complex.exp_int_mul_two_pi_mul_I n

def IsOpen (f : ℝ → ℂ) : Prop := ¬ ∃ σ : ℂ, ClosureFactor f σ

theorem isOpen_iff (f : ℝ → ℂ) : IsOpen f ↔ ¬ ∃ σ : ℂ, ClosureFactor f σ := Iff.rfl

theorem phase_itself_is_open : IsOpen (fun θ : ℝ => (θ : ℂ)) := by
  rintro ⟨σ, hσ⟩
  have h0 : ((2 * Real.pi : ℝ) : ℂ) = 0 := by simpa using hσ 0
  have hR : (2 * Real.pi : ℝ) = 0 := Complex.ofReal_injective h0
  linarith [Real.pi_pos]

theorem open_not_bosonic (f : ℝ → ℂ) (h : IsOpen f) : ¬ IsBosonicF f := by
  intro hb
  exact h ⟨1, hb⟩

theorem open_not_fermionic (f : ℝ → ℂ) (h : IsOpen f) : ¬ IsFermionicF f := by
  intro hf
  exact h ⟨-1, hf⟩

theorem open_excludes_closed (f : ℝ → ℂ) (h : IsOpen f) (σ : ℂ) :
    ¬ ClosureFactor f σ := by
  intro hc
  exact h ⟨σ, hc⟩

theorem clos_translate (f : ℝ → ℂ) (σ : ℂ) (h : ClosureFactor f σ) :
    ∀ (n : ℕ) (θ : ℝ), f (θ + (n : ℝ) * (2 * Real.pi)) = σ ^ n * f θ := by
  intro n
  induction n with
  | zero => intro θ; simp
  | succ k ih =>
      intro θ
      have hstep : f (θ + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi)
          = σ * f (θ + (k : ℝ) * (2 * Real.pi)) := h _
      have harith : θ + ((Nat.succ k : ℕ) : ℝ) * (2 * Real.pi)
          = θ + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [harith, hstep, ih θ, pow_succ]
      ring

theorem clos_periodic_of_root (f : ℝ → ℂ) (σ : ℂ) (n : ℕ)
    (h : ClosureFactor f σ) (hσ : σ ^ n = 1) :
    ∀ θ : ℝ, f (θ + (n : ℝ) * (2 * Real.pi)) = f θ := by
  intro θ
  rw [clos_translate f σ h n θ, hσ, one_mul]

theorem bosonic_period_two_pi (f : ℝ → ℂ) (h : IsBosonicF f) :
    ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := by
  intro θ
  have := h θ
  simpa using this

theorem fermionic_period_four_pi (f : ℝ → ℂ) (h : IsFermionicF f) :
    ∀ θ : ℝ, f (θ + 4 * Real.pi) = f θ :=
  ProjectionPhysics.VibrationStatistics.fermionic_four_pi f h

end ProjectionPhysics.VibrationClosure
