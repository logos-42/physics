import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

noncomputable section
open Matrix

namespace PauliMathlib

abbrev Mat2C : Type := Matrix (Fin 2) (Fin 2) ℂ

def σ₁ : Mat2C := !![ 0, 1; 1, 0 ]

def σ₂ : Mat2C := !![ 0, -Complex.I; Complex.I, 0 ]

def σ₃ : Mat2C := !![ 1, 0; 0, -1 ]

theorem sigma1_sq : σ₁ * σ₁ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ₁, Matrix.mul_apply]

theorem sigma2_sq : σ₂ * σ₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ₂, Matrix.mul_apply]

theorem sigma3_sq : σ₃ * σ₃ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ₃, Matrix.mul_apply]

theorem sigma1_sigma2_anticommute :
    σ₁ * σ₂ + σ₂ * σ₁ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ₁, σ₂]

theorem sigma12_sq : (σ₁ * σ₂) * (σ₁ * σ₂) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ₁, σ₂]

theorem sigma3_from_sigma12 : σ₃ = (-Complex.I : ℂ) • (σ₁ * σ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ₁, σ₂, σ₃]

theorem clifford_core_mathlib :
    (σ₁ * σ₁ = 1) ∧ (σ₂ * σ₂ = 1) ∧
    (σ₁ * σ₂ + σ₂ * σ₁ = 0) ∧ ((σ₁ * σ₂) * (σ₁ * σ₂) = -1) := by
  constructor
  · exact sigma1_sq
  constructor
  · exact sigma2_sq
  constructor
  · exact sigma1_sigma2_anticommute
  · exact sigma12_sq

end PauliMathlib

end
