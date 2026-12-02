import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

noncomputable section
open Matrix

namespace LorentzRebuild

abbrev Spacetime : Type := Fin 2 → ℝ

def eta : Matrix (Fin 2) (Fin 2) ℝ := !![ -1, 0; 0, 1 ]

def boost (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ Real.cosh θ, -Real.sinh θ; -Real.sinh θ, Real.cosh θ ]

def IsLorentz (Λ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Λᵀ * eta * Λ = eta

theorem boost_is_lorentz (θ : ℝ) : IsLorentz (boost θ) := by
  unfold IsLorentz boost eta

  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply] <;> ring_nf <;>
    rw [← Real.cosh_sq_sub_sinh_sq θ] <;> ring

def beta (θ : ℝ) : ℝ := Real.tanh θ

def gamma (θ : ℝ) : ℝ := Real.cosh θ

theorem gamma_sq_minus_beta_sq (θ : ℝ) :
    gamma θ ^ 2 - (gamma θ ^ 2) * (beta θ ^ 2) = 1 := by
  unfold gamma beta
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh θ ≠ 0 := Real.cosh_pos θ |>.ne'
  field_simp [hcosh]
  rw [Real.cosh_sq_sub_sinh_sq]

theorem boost_mul_boost (θ₁ θ₂ : ℝ) :
    boost θ₁ * boost θ₂ = boost (θ₁ + θ₂) := by
  unfold boost
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Real.sinh_add, Real.cosh_add] <;> ring

theorem rapidity_add_velocity_add (θ₁ θ₂ : ℝ) :
    Real.tanh (θ₁ + θ₂) =
      (Real.tanh θ₁ + Real.tanh θ₂) / (1 + Real.tanh θ₁ * Real.tanh θ₂) := by

  have hcosh1 : Real.cosh θ₁ ≠ 0 := Real.cosh_pos θ₁ |>.ne'
  have hcosh2 : Real.cosh θ₂ ≠ 0 := Real.cosh_pos θ₂ |>.ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
  rw [Real.tanh_eq_sinh_div_cosh]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh1, hcosh2]

theorem finite_rapidity_never_reaches_light (θ : ℝ) :
    Real.tanh θ < 1 := by
  exact Real.tanh_lt_one θ

def boostCoord (θ : ℝ) (p : Spacetime) : Spacetime :=
  ![ Real.cosh θ * p 0 - Real.sinh θ * p 1
   , -Real.sinh θ * p 0 + Real.cosh θ * p 1 ]

theorem boost_time_component (θ : ℝ) (p : Spacetime) :
    (boostCoord θ p) 0 = Real.cosh θ * p 0 - Real.sinh θ * p 1 := by
  simp [boostCoord]

theorem boost_space_component (θ : ℝ) (p : Spacetime) :
    (boostCoord θ p) 1 = -Real.sinh θ * p 0 + Real.cosh θ * p 1 := by
  simp [boostCoord]

end LorentzRebuild

end
