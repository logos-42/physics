import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.VibrationStatistics
import ProjectionPhysics.Explorations.VibrationSpinStatistics

noncomputable section

namespace ProjectionPhysics.ExchangeStatistics

open ProjectionPhysics.VibrationSpinStatistics

def IsLoopPhase (χ : ℤ → ℂ) : Prop :=
  χ 0 = 1 ∧ ∀ a b : ℤ, χ (a + b) = χ a * χ b

theorem loopPhase_zero (χ : ℤ → ℂ) (h : IsLoopPhase χ) : χ 0 = 1 := h.1

theorem loopPhase_add (χ : ℤ → ℂ) (h : IsLoopPhase χ) (a b : ℤ) :
    χ (a + b) = χ a * χ b := h.2 a b

theorem loopPhase_pow (χ : ℤ → ℂ) (h : IsLoopPhase χ) (n : ℕ) :
    χ (n : ℤ) = (χ 1) ^ n := by
  induction n with
  | zero => simpa using h.1
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hcast, h.2, ih, pow_succ]

theorem loopPhase_neg (χ : ℤ → ℂ) (h : IsLoopPhase χ) (a : ℤ) :
    χ (-a) * χ a = 1 := by
  have hsum : χ (-a + a) = χ (-a) * χ a := h.2 (-a) a
  have hz : -a + a = 0 := by ring
  rw [hz, h.1] at hsum
  exact hsum.symm

theorem phase_is_root_of_unity (χ : ℤ → ℂ) (h : IsLoopPhase χ) (N : ℕ)
    (hN : χ (N : ℤ) = 1) : (χ 1) ^ N = 1 := by
  rw [← loopPhase_pow χ h N]
  exact hN

def IsTwoClassPhase (χ : ℤ → ℂ) : Prop := IsLoopPhase χ ∧ χ 2 = 1

theorem two_class_phase_values (χ : ℤ → ℂ) (h : IsTwoClassPhase χ) :
    χ 1 = 1 ∨ χ 1 = -1 := by
  obtain ⟨hlp, h2⟩ := h
  have htwist : χ 2 = χ 1 * χ 1 := loopPhase_add χ hlp 1 1
  have hsq : χ 1 * χ 1 = 1 := by rw [← htwist]; exact h2
  exact sq_one_two_values (χ 1) hsq

theorem full_twist_is_double_exchange (χ : ℤ → ℂ) (h : IsLoopPhase χ) :
    χ 2 = χ 1 * χ 1 := by
  simpa using h.2 1 1

def circleCharacter (α : ℝ) : ℤ → ℂ := fun n => Complex.exp ((α * (n : ℝ)) * Complex.I)

theorem circleCharacter_is_loop_phase (α : ℝ) :
    IsLoopPhase (circleCharacter α) := by
  constructor
  · simp [circleCharacter]
  · intro a b
    unfold circleCharacter
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

def FactorsThroughClass {Loop : Type*} (χ : Loop → ℂ) (F : Fin 2 → ℂ)
    (cls : Loop → Fin 2) : Prop := ∀ ℓ, χ ℓ = F (cls ℓ)

theorem same_class_same_phase {Loop : Type*} (χ : Loop → ℂ) (F : Fin 2 → ℂ)
    (cls : Loop → Fin 2) (h : FactorsThroughClass χ F cls)
    (ℓ₁ ℓ₂ : Loop) (hc : cls ℓ₁ = cls ℓ₂) : χ ℓ₁ = χ ℓ₂ := by
  rw [h ℓ₁, h ℓ₂, hc]

theorem exchange_phase_eq_closure_phase {Loop : Type*} (χ : Loop → ℂ) (F : Fin 2 → ℂ)
    (cls : Loop → Fin 2) (h : FactorsThroughClass χ F cls)
    (exch rot : Loop) (hc : cls exch = cls rot) : χ exch = χ rot :=
  same_class_same_phase χ F cls h exch rot hc

end ProjectionPhysics.ExchangeStatistics
