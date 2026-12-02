import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

noncomputable section
open Matrix

namespace DiracMathlib

abbrev Mat4C : Type := Matrix (Fin 4) (Fin 4) ℂ

abbrev DiracSpinor : Type := Fin 4 → ℂ

def gamma0 : Mat4C := !![ 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0 ]

def gamma1 : Mat4C := !![ 0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0 ]

def gamma2 : Mat4C := !![ 0, 0, 0, -Complex.I; 0, 0, Complex.I, 0;
                    0, Complex.I, 0, 0; -Complex.I, 0, 0, 0 ]

def gamma3 : Mat4C := !![ 0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0 ]

def ψL (ψ : DiracSpinor) : Fin 2 → ℂ := fun i => ψ ⟨i.val, by omega⟩

def ψR (ψ : DiracSpinor) : Fin 2 → ℂ := fun i => ψ ⟨i.val + 2, by omega⟩

theorem gamma0_sq : gamma0 * gamma0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma0, Matrix.mul_apply, Fin.sum_univ_four]

theorem gamma1_sq : gamma1 * gamma1 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma1, Matrix.mul_apply, Fin.sum_univ_four]

theorem gamma2_sq : gamma2 * gamma2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma2, Matrix.mul_apply, Fin.sum_univ_four]

theorem gamma3_sq : gamma3 * gamma3 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma3, Matrix.mul_apply, Fin.sum_univ_four]

theorem gamma0_gamma1_anticommute :
    gamma0 * gamma1 + gamma1 * gamma0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma0, gamma1]

theorem gamma0_gamma2_anticommute :
    gamma0 * gamma2 + gamma2 * gamma0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma0, gamma2]

theorem gamma0_gamma3_anticommute :
    gamma0 * gamma3 + gamma3 * gamma0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma0, gamma3]

theorem gamma1_gamma2_anticommute :
    gamma1 * gamma2 + gamma2 * gamma1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma1, gamma2]

theorem gamma1_gamma3_anticommute :
    gamma1 * gamma3 + gamma3 * gamma1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma1, gamma3]

theorem gamma2_gamma3_anticommute :
    gamma2 * gamma3 + gamma3 * gamma2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma2, gamma3]

theorem gamma0_act_0 (ψ : DiracSpinor) :
    (gamma0.mulVec ψ) ⟨0, by decide⟩ = ψ ⟨2, by decide⟩ := by
  change (∑ j : Fin 4, gamma0 ⟨0, by decide⟩ j * ψ j) = ψ ⟨2, by decide⟩
  simp [gamma0, Fin.sum_univ_four]

theorem gamma0_act_1 (ψ : DiracSpinor) :
    (gamma0.mulVec ψ) ⟨1, by decide⟩ = ψ ⟨3, by decide⟩ := by
  change (∑ j : Fin 4, gamma0 ⟨1, by decide⟩ j * ψ j) = ψ ⟨3, by decide⟩
  simp [gamma0, Fin.sum_univ_four]

theorem gamma0_act_2 (ψ : DiracSpinor) :
    (gamma0.mulVec ψ) ⟨2, by decide⟩ = ψ ⟨0, by decide⟩ := by
  change (∑ j : Fin 4, gamma0 ⟨2, by decide⟩ j * ψ j) = ψ ⟨0, by decide⟩
  simp [gamma0, Fin.sum_univ_four]

theorem gamma0_act_3 (ψ : DiracSpinor) :
    (gamma0.mulVec ψ) ⟨3, by decide⟩ = ψ ⟨1, by decide⟩ := by
  change (∑ j : Fin 4, gamma0 ⟨3, by decide⟩ j * ψ j) = ψ ⟨1, by decide⟩
  simp [gamma0, Fin.sum_univ_four]

theorem mass_equation_couples_chiralities (ψ : DiracSpinor) :
    gamma0.mulVec ψ = ψ ↔ ψL ψ = ψR ψ := by
  constructor
  · intro h

    funext i
    fin_cases i
    ·
      have h0 := congrArg (fun s : DiracSpinor => s ⟨0, by decide⟩) h
      change (gamma0.mulVec ψ) ⟨0, by decide⟩ = ψ ⟨0, by decide⟩ at h0
      rw [gamma0_act_0] at h0
      exact h0.symm
    ·
      have h1 := congrArg (fun s : DiracSpinor => s ⟨1, by decide⟩) h
      change (gamma0.mulVec ψ) ⟨1, by decide⟩ = ψ ⟨1, by decide⟩ at h1
      rw [gamma0_act_1] at h1
      exact h1.symm
  · intro hLR

    ext i
    fin_cases i
    ·
      have h0 := congrArg (fun s : Fin 2 → ℂ => s ⟨0, by decide⟩) hLR

      simp [ψL, ψR] at h0
      rw [gamma0_act_0]
      exact h0.symm
    ·
      have h1 := congrArg (fun s : Fin 2 → ℂ => s ⟨1, by decide⟩) hLR
      simp [ψL, ψR] at h1
      rw [gamma0_act_1]
      exact h1.symm
    ·
      have h0 := congrArg (fun s : Fin 2 → ℂ => s ⟨0, by decide⟩) hLR
      simp [ψL, ψR] at h0
      rw [gamma0_act_2]
      exact h0
    ·
      have h1 := congrArg (fun s : Fin 2 → ℂ => s ⟨1, by decide⟩) hLR
      simp [ψL, ψR] at h1
      rw [gamma0_act_3]
      exact h1

theorem zero_mass_has_chiral_asymmetry :
    ∃ ψ : DiracSpinor, gamma0.mulVec ψ ≠ ψ := by

  refine ⟨![1, 0, 0, 0], ?_⟩
  intro h
  have h0 := congrArg (fun s : DiracSpinor => s ⟨0, by decide⟩) h

  change (gamma0.mulVec ![1, 0, 0, 0]) ⟨0, by decide⟩ =
    (![1, 0, 0, 0]) ⟨0, by decide⟩ at h0
  rw [gamma0_act_0] at h0
  norm_num at h0

end DiracMathlib

end
