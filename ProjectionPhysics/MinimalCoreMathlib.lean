import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open Matrix

namespace MinimalCoreMathlib

abbrev Mat2C : Type := Matrix (Fin 2) (Fin 2) ℂ

abbrev Spinor : Type := Fin 2 → ℂ

def σ₁ : Mat2C := !![ 0, 1; 1, 0 ]

def σ₂ : Mat2C := !![ 0, -Complex.I; Complex.I, 0 ]

def σ₃ : Mat2C := !![ 1, 0; 0, -1 ]

theorem normal_direction_emerges :
    σ₃ = (-Complex.I : ℂ) • (σ₁ * σ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ₁, σ₂, σ₃]

theorem spin_normal_flow_nonzero (ψ : Spinor) (h : ψ ≠ 0) :
    σ₃.mulVec ψ ≠ 0 := by

  have hsq : σ₃ * σ₃ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ₃, Matrix.mul_apply]
  intro hz
  apply h

  calc
    ψ = σ₃.mulVec (σ₃.mulVec ψ) := by
      have : σ₃.mulVec (σ₃.mulVec ψ) = (σ₃ * σ₃).mulVec ψ := by
        simp [Matrix.mulVec_mulVec]
      rw [this, hsq]
      simp
    _ = σ₃.mulVec 0 := by rw [hz]
    _ = 0 := by simp

def spinFlow (ψ : Spinor) : Spinor := σ₁.mulVec ψ

def anchorMassSq (ψ : Spinor) : ℝ :=
  Complex.normSq ((spinFlow ψ) ⟨0, by decide⟩) +
  Complex.normSq ((spinFlow ψ) ⟨1, by decide⟩)

theorem sigma1_sq : σ₁ * σ₁ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ₁, Matrix.mul_apply]

theorem spinFlow_0 (ψ : Spinor) :
    (spinFlow ψ) ⟨0, by decide⟩ = ψ ⟨1, by decide⟩ := by
  unfold spinFlow
  change (∑ j : Fin 2, σ₁ ⟨0, by decide⟩ j * ψ j) = ψ ⟨1, by decide⟩
  simp [σ₁, Fin.sum_univ_two]

theorem spinFlow_1 (ψ : Spinor) :
    (spinFlow ψ) ⟨1, by decide⟩ = ψ ⟨0, by decide⟩ := by
  unfold spinFlow
  change (∑ j : Fin 2, σ₁ ⟨1, by decide⟩ j * ψ j) = ψ ⟨0, by decide⟩
  simp [σ₁, Fin.sum_univ_two]

theorem anchorMassSq_component (ψ : Spinor) :
    anchorMassSq ψ = Complex.normSq (ψ ⟨1, by decide⟩) +
      Complex.normSq (ψ ⟨0, by decide⟩) := by
  unfold anchorMassSq
  rw [spinFlow_0, spinFlow_1]

theorem nonzero_spinor_has_component (ψ : Spinor) (h : ψ ≠ 0) :
    ψ ⟨0, by decide⟩ ≠ 0 ∨ ψ ⟨1, by decide⟩ ≠ 0 := by
  by_contra hcon
  apply h

  push Not at hcon
  funext i
  fin_cases i
  · exact hcon.1
  · exact hcon.2

theorem anchorMassSq_pos_of_nonzero (ψ : Spinor) (h : ψ ≠ 0) :
    0 < anchorMassSq ψ := by
  rw [anchorMassSq_component]

  rw [add_comm]

  rcases nonzero_spinor_has_component ψ h with h0 | h1
  ·
    have hp : 0 < Complex.normSq (ψ ⟨0, by decide⟩) := by
      exact Complex.normSq_pos.mpr h0

    have hn1 : 0 ≤ Complex.normSq (ψ ⟨1, by decide⟩) := by
      exact Complex.normSq_nonneg _
    linarith
  ·
    have hp : 0 < Complex.normSq (ψ ⟨1, by decide⟩) := by
      exact Complex.normSq_pos.mpr h1
    have hn0 : 0 ≤ Complex.normSq (ψ ⟨0, by decide⟩) := by
      exact Complex.normSq_nonneg _
    linarith

theorem anchorMassSq_zero_of_zero (ψ : Spinor) (h : ψ = 0) :
    anchorMassSq ψ = 0 := by
  subst ψ
  simp [anchorMassSq, spinFlow, σ₁, Matrix.mulVec]

theorem core_proposition_mathlib :
    (∀ ψ : Spinor, ψ ≠ 0 → 0 < anchorMassSq ψ) ∧
    (anchorMassSq 0 = 0) := by
  constructor
  · intro ψ h
    exact anchorMassSq_pos_of_nonzero ψ h
  · exact anchorMassSq_zero_of_zero 0 rfl

def glueballMassSq3 (ψ₁ ψ₂ ψ₃ : Spinor) : ℝ :=
  anchorMassSq ψ₁ + anchorMassSq ψ₂ + anchorMassSq ψ₃

theorem glueballMassSq3_pos (ψ₁ ψ₂ ψ₃ : Spinor)
    (h1 : ψ₁ ≠ 0) (h2 : ψ₂ ≠ 0) (h3 : ψ₃ ≠ 0) :
    0 < glueballMassSq3 ψ₁ ψ₂ ψ₃ := by
  unfold glueballMassSq3
  have p1 : 0 < anchorMassSq ψ₁ := anchorMassSq_pos_of_nonzero ψ₁ h1
  have p2 : 0 < anchorMassSq ψ₂ := anchorMassSq_pos_of_nonzero ψ₂ h2
  have p3 : 0 < anchorMassSq ψ₃ := anchorMassSq_pos_of_nonzero ψ₃ h3
  linarith

theorem entangled_triplet_flow_nonzero (ψ : Spinor) (h : ψ ≠ 0) :
    (σ₁ + σ₂ + σ₃).mulVec ψ ≠ 0 := by

  have hdet : Matrix.det (σ₁ + σ₂ + σ₃) ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [σ₁, σ₂, σ₃]

    have h2 : (1 + -Complex.I) * (1 + Complex.I) = 2 := by
      apply Complex.ext <;> norm_num
    rw [h2]
    norm_num

  letI : Invertible (Matrix.det (σ₁ + σ₂ + σ₃)) := invertibleOfNonzero hdet
  letI : Invertible (σ₁ + σ₂ + σ₃) :=
    Matrix.invertibleOfDetInvertible (σ₁ + σ₂ + σ₃)
  intro hz
  apply h

  calc
    ψ = (σ₁ + σ₂ + σ₃)⁻¹.mulVec ((σ₁ + σ₂ + σ₃).mulVec ψ) := by
      have : (σ₁ + σ₂ + σ₃)⁻¹.mulVec ((σ₁ + σ₂ + σ₃).mulVec ψ) =
          ((σ₁ + σ₂ + σ₃)⁻¹ * (σ₁ + σ₂ + σ₃)).mulVec ψ := by
        simp [Matrix.mulVec_mulVec]
      rw [this]
      simp
    _ = (σ₁ + σ₂ + σ₃)⁻¹.mulVec 0 := by rw [hz]
    _ = 0 := by simp

end MinimalCoreMathlib

end
