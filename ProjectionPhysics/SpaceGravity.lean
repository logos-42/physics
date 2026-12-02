import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace SpaceGravity

abbrev Mat2R := Matrix (Fin 2) (Fin 2) ℝ

def gordonMetric (v c : ℝ) : Mat2R :=
  !![ 1 - v*v/(c*c), v/(c*c); v/(c*c), -1/(c*c) ]

theorem gordon_flat_is_minkowski (c : ℝ) (_hc : c ≠ 0) :
    gordonMetric 0 c = !![ 1, 0; 0, -1/(c*c) ] := by
  unfold gordonMetric
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem gordon_det (v c : ℝ) (hc : c ≠ 0) :
    Matrix.det (gordonMetric v c) = -1 / (c*c) := by
  rw [Matrix.det_fin_two]
  unfold gordonMetric
  simp
  field_simp [hc]
  ring_nf

def gordonInverse (v c : ℝ) : Mat2R :=
  !![ 1, v; v, -(c*c - v*v) ]

theorem gordon_inverse_mul (v c : ℝ) (hc : c ≠ 0) :
    gordonInverse v c * gordonMetric v c = 1 := by
  unfold gordonInverse gordonMetric
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply] <;> field_simp [hc] <;> ring

def fourMomentum (E p c : ℝ) : Fin 2 → ℝ :=
  ![ E/c, p ]

def photonMomentum (E c : ℝ) : Fin 2 → ℝ :=
  ![ E/c, E/c ]

theorem photon_massless_metric_condition (c : ℝ) (hc : c ≠ 0) :
    (gordonMetric 0 c) ⟨0, by decide⟩ ⟨0, by decide⟩ +
    (gordonMetric 0 c) ⟨1, by decide⟩ ⟨1, by decide⟩ * c^2 = 0 := by
  unfold gordonMetric
  simp
  field_simp [hc]
  ring

def massiveMomentum (m u c : ℝ) : Fin 2 → ℝ :=
  ![ m*c*c / Real.sqrt (2*c*u - u*u), m*(c-u)*c / Real.sqrt (2*c*u - u*u) ]

def gordonProperTimeSq (v c : ℝ) (dt dx : ℝ) : ℝ :=
  dt^2 - (dx - v * dt)^2 / c^2

theorem gordon_proper_time_eq_metric (v c : ℝ) (dt dx : ℝ) (hc : c ≠ 0) :
    gordonProperTimeSq v c dt dx =
      (gordonMetric v c) ⟨0, by decide⟩ ⟨0, by decide⟩ * dt^2 +
      (gordonMetric v c) ⟨0, by decide⟩ ⟨1, by decide⟩ * (dt * dx) +
      (gordonMetric v c) ⟨1, by decide⟩ ⟨0, by decide⟩ * (dt * dx) +
      (gordonMetric v c) ⟨1, by decide⟩ ⟨1, by decide⟩ * dx^2 := by
  unfold gordonProperTimeSq gordonMetric
  simp
  field_simp [hc]
  ring

theorem gordon_photon_proper_time_zero (v c : ℝ) (dt dx : ℝ)
    (hc : c ≠ 0) (h : dx - v * dt = c * dt) :
    gordonProperTimeSq v c dt dx = 0 := by
  unfold gordonProperTimeSq
  rw [h]
  field_simp [hc]
  ring

theorem gordon_photon_proper_time_zero_rev (v c : ℝ) (dt dx : ℝ)
    (hc : c ≠ 0) (h : dx - v * dt = -c * dt) :
    gordonProperTimeSq v c dt dx = 0 := by
  unfold gordonProperTimeSq
  rw [h]
  field_simp [hc]
  ring

theorem gordon_weak_field_matches_newton (v c : ℝ) (hc : c ≠ 0) :
    (gordonMetric v c) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 - 2 * (v * v / 2) / (c * c) := by
  unfold gordonMetric
  simp
  field_simp [hc]

def GR_DERIVATION_SCOPE : String :=
  "代数骨架: Gordon 度规 + 动量守恒 + 光子/质量动量; 完整曲率/场方程在数值层"

end SpaceGravity
