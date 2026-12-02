import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ProjectionPhysics.Explorations.ExchangeStatistics
import ProjectionPhysics.Explorations.VibrationSpinStatistics

noncomputable section

namespace ProjectionPhysics.DimensionSelection

open ProjectionPhysics.ExchangeStatistics

theorem circleCharacter_one (α : ℝ) :
    circleCharacter α 1 = Complex.exp ((α : ℂ) * Complex.I) := by
  unfold circleCharacter
  simp

theorem im_exp_pi_div_three :
    Complex.im (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) = Real.sqrt 3 / 2 := by
  rw [Complex.exp_im]
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.exp_zero, Real.sin_pi_div_three]

theorem Z_char_not_two_valued :
    ∃ α : ℝ, IsLoopPhase (circleCharacter α) ∧
      circleCharacter α 1 ≠ 1 ∧ circleCharacter α 1 ≠ -1 := by
  refine ⟨Real.pi / 3, circleCharacter_is_loop_phase _, ?_, ?_⟩
  · rw [circleCharacter_one]
    intro h
    have h2 := congrArg Complex.im h
    rw [im_exp_pi_div_three] at h2
    simp at h2
  · rw [circleCharacter_one]
    intro h
    have h2 := congrArg Complex.im h
    rw [im_exp_pi_div_three] at h2
    simp at h2

theorem R1_algebraic_core :
    (∃ α : ℝ, IsLoopPhase (circleCharacter α) ∧
        circleCharacter α 1 ≠ 1 ∧ circleCharacter α 1 ≠ -1) ∧
    (∀ χ : ℤ → ℂ, IsTwoClassPhase χ → χ 1 = 1 ∨ χ 1 = -1) :=
  ⟨Z_char_not_two_valued, fun _ h => two_class_phase_values _ h⟩

def TwoClassStatistics (d : ℕ) : Prop := 3 ≤ d

def NonTrivialLinking (d : ℕ) : Prop := d ≤ 3

theorem dim_two_fails_statistics : ¬ TwoClassStatistics 2 := by
  simp [TwoClassStatistics]

theorem dim_four_fails_linking : ¬ NonTrivialLinking 4 := by
  simp [NonTrivialLinking]

theorem dim_three_satisfies_both : TwoClassStatistics 3 ∧ NonTrivialLinking 3 :=
  ⟨le_refl 3, le_refl 3⟩

theorem dimension_is_three (d : ℕ) (h1 : TwoClassStatistics d) (h2 : NonTrivialLinking d) :
    d = 3 :=
  le_antisymm h2 h1

theorem dimension_characterization (d : ℕ) :
    (TwoClassStatistics d ∧ NonTrivialLinking d) ↔ d = 3 := by
  constructor
  · intro h
    exact le_antisymm h.2 h.1
  · intro h
    subst h
    exact ⟨le_refl 3, le_refl 3⟩

theorem both_requirements_needed :
    (∃ d : ℕ, TwoClassStatistics d ∧ d ≠ 3) ∧ (∃ d : ℕ, NonTrivialLinking d ∧ d ≠ 3) :=
  ⟨⟨4, by norm_num [TwoClassStatistics], by norm_num⟩,
   ⟨2, by norm_num [NonTrivialLinking], by norm_num⟩⟩

end ProjectionPhysics.DimensionSelection
