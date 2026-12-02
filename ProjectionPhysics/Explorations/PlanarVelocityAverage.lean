import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ProjectionPhysics.PlanarVelocityAverage

open scoped BigOperators

noncomputable def meanSquare (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, (f t) ^ 2

lemma period_ne_zero {ω : ℝ} (hω : ω ≠ 0) : (2 * Real.pi / ω) ≠ 0 := by
  exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω

lemma omega_mul_period {ω : ℝ} (hω : ω ≠ 0) :
    ω * (2 * Real.pi / ω) = 2 * Real.pi := by
  field_simp [hω]

theorem meanSquare_const (B T : ℝ) (hT : T ≠ 0) :
    meanSquare (fun _ : ℝ => B) T = B ^ 2 := by
  unfold meanSquare
  simp [hT]

theorem meanSquare_cos (A ω : ℝ) (hω : ω ≠ 0) :
    meanSquare (fun t : ℝ => A * Real.cos (ω * t)) (2 * Real.pi / ω) = A ^ 2 / 2 := by
  unfold meanSquare
  have hT : (2 * Real.pi / ω) ≠ 0 := period_ne_zero hω
  have hbound : ω * (2 * Real.pi / ω) = 2 * Real.pi := omega_mul_period hω
  calc
    (1 / (2 * Real.pi / ω)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (A * Real.cos (ω * t)) ^ 2)
        = (1 / (2 * Real.pi / ω)) *
            (A ^ 2 * (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (Real.cos (ω * t)) ^ 2)) := by
              congr 1
              simp_rw [mul_pow]
              rw [intervalIntegral.integral_const_mul]
    _ = (1 / (2 * Real.pi / ω)) *
            (A ^ 2 * (ω⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), (Real.cos u) ^ 2)) := by
              rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => (Real.cos u) ^ 2) hω]
              simp [hbound]
    _ = A ^ 2 / 2 := by
              simp [Real.cos_two_pi]
              field_simp [hω, Real.pi_ne_zero]

theorem meanSquare_sin (A ω : ℝ) (hω : ω ≠ 0) :
    meanSquare (fun t : ℝ => A * Real.sin (ω * t)) (2 * Real.pi / ω) = A ^ 2 / 2 := by
  unfold meanSquare
  have hT : (2 * Real.pi / ω) ≠ 0 := period_ne_zero hω
  have hbound : ω * (2 * Real.pi / ω) = 2 * Real.pi := omega_mul_period hω
  calc
    (1 / (2 * Real.pi / ω)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (A * Real.sin (ω * t)) ^ 2)
        = (1 / (2 * Real.pi / ω)) *
            (A ^ 2 * (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (Real.sin (ω * t)) ^ 2)) := by
              congr 1
              simp_rw [mul_pow]
              rw [intervalIntegral.integral_const_mul]
    _ = (1 / (2 * Real.pi / ω)) *
            (A ^ 2 * (ω⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 2)) := by
              rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => (Real.sin u) ^ 2) hω]
              simp [hbound]
    _ = A ^ 2 / 2 := by
              simp [Real.sin_two_pi]
              field_simp [hω, Real.pi_ne_zero]

theorem planar_mean_square_equality (A ω : ℝ) (hω : ω ≠ 0) :
    meanSquare (fun t : ℝ => A * Real.cos (ω * t)) (2 * Real.pi / ω) =
      meanSquare (fun t : ℝ => A * Real.sin (ω * t)) (2 * Real.pi / ω) := by
  rw [meanSquare_cos A ω hω, meanSquare_sin A ω hω]

theorem normal_mean_square_splits (A B ω : ℝ) (hω : ω ≠ 0)
    (hB : B ^ 2 ≠ A ^ 2 / 2) :
    meanSquare (fun _ : ℝ => B) (2 * Real.pi / ω) ≠
      meanSquare (fun t : ℝ => A * Real.cos (ω * t)) (2 * Real.pi / ω) := by
  rw [meanSquare_const B (2 * Real.pi / ω) (period_ne_zero hω), meanSquare_cos A ω hω]
  exact hB

noncomputable def meanSquareWeight (f : ℝ → ℝ) (T c2 : ℝ) : ℝ :=
  meanSquare f T / c2

theorem planar_mean_weight_equality (A ω c2 : ℝ) (hω : ω ≠ 0) :
    meanSquareWeight (fun t : ℝ => A * Real.cos (ω * t)) (2 * Real.pi / ω) c2 =
      meanSquareWeight (fun t : ℝ => A * Real.sin (ω * t)) (2 * Real.pi / ω) c2 := by
  unfold meanSquareWeight
  rw [planar_mean_square_equality A ω hω]

end ProjectionPhysics.PlanarVelocityAverage
