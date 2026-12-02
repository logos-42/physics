import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.StrictSpeedBoundary
import ProjectionPhysics.Explorations.AveragedWeightBridge

namespace ProjectionPhysics.NormalCompensation

open ProjectionPhysics
open ProjectionPhysics.StrictSpeedBoundary
open ProjectionPhysics.AveragedWeightBridge
open ProjectionPhysics.CompactFiberSpectrumValidation

noncomputable def normalSqFromSpeed (Ax Ay c ω : ℝ) (t : ℝ) : ℝ :=
  c ^ 2 - (Ax * Real.cos (ω * t)) ^ 2 - (Ay * Real.sin (ω * t)) ^ 2

theorem pointwise_speed_with_normalSq (Ax Ay c ω : ℝ) (t : ℝ) :
    (Ax * Real.cos (ω * t)) ^ 2 +
      (Ay * Real.sin (ω * t)) ^ 2 +
      normalSqFromSpeed Ax Ay c ω t = c ^ 2 := by
  unfold normalSqFromSpeed
  ring

theorem normalSq_zero (Ax Ay c ω : ℝ) :
    normalSqFromSpeed Ax Ay c ω 0 = c ^ 2 - Ax ^ 2 := by
  unfold normalSqFromSpeed
  simp [Real.cos_zero, Real.sin_zero]

theorem normalSq_quarter (Ax Ay c ω : ℝ) (hω : ω ≠ 0) :
    normalSqFromSpeed Ax Ay c ω (quarterTime ω) = c ^ 2 - Ay ^ 2 := by
  unfold normalSqFromSpeed
  rw [omega_mul_quarter hω]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem normalSq_const_of_equal_squares (Ax Ay c ω : ℝ)
    (hxy : Ax ^ 2 = Ay ^ 2) (t : ℝ) :
    normalSqFromSpeed Ax Ay c ω t = c ^ 2 - Ax ^ 2 := by
  unfold normalSqFromSpeed
  rw [mul_pow, mul_pow]
  rw [← hxy]
  have htrig := Real.sin_sq_add_cos_sq (ω * t)
  nlinarith

theorem normalSq_not_const_of_unequal_squares (Ax Ay c ω : ℝ) (hω : ω ≠ 0)
    (hxy : Ax ^ 2 ≠ Ay ^ 2) :
    ∃ t u : ℝ, normalSqFromSpeed Ax Ay c ω t ≠
      normalSqFromSpeed Ax Ay c ω u := by
  refine ⟨0, quarterTime ω, ?_⟩
  rw [normalSq_zero, normalSq_quarter Ax Ay c ω hω]
  intro h
  apply hxy
  nlinarith

theorem normalSq_endpoint_compensation (Ax Ay c ω : ℝ) (hω : ω ≠ 0) :
    normalSqFromSpeed Ax Ay c ω (quarterTime ω) -
      normalSqFromSpeed Ax Ay c ω 0 = Ax ^ 2 - Ay ^ 2 := by
  rw [normalSq_quarter Ax Ay c ω hω, normalSq_zero]
  ring

theorem normalSq_nonneg (Ax Ay c ω t : ℝ)
    (hAx : Ax ^ 2 ≤ c ^ 2) (hAy : Ay ^ 2 ≤ c ^ 2) :
    0 ≤ normalSqFromSpeed Ax Ay c ω t := by
  unfold normalSqFromSpeed
  rw [mul_pow, mul_pow]
  have htrig := Real.sin_sq_add_cos_sq (ω * t)
  have hcos_nonneg : 0 ≤ Real.cos (ω * t) ^ 2 := sq_nonneg _
  have hsin_nonneg : 0 ≤ Real.sin (ω * t) ^ 2 := sq_nonneg _
  nlinarith

noncomputable def compensatedDenominator (Ax Ay c ω : ℝ) (t : ℝ) : ℝ :=
  normalSqFromSpeed Ax Ay c ω t - Ax ^ 2 / 2

theorem compensatedDenominator_endpoint_difference (Ax Ay c ω : ℝ) (hω : ω ≠ 0) :
    compensatedDenominator Ax Ay c ω (quarterTime ω) -
      compensatedDenominator Ax Ay c ω 0 = Ax ^ 2 - Ay ^ 2 := by
  unfold compensatedDenominator
  rw [normalSq_quarter Ax Ay c ω hω, normalSq_zero]
  ring

theorem compensatedDenominator_circle (A c ω t : ℝ) :
    compensatedDenominator A A c ω t = c ^ 2 - 3 * A ^ 2 / 2 := by
  unfold compensatedDenominator
  rw [normalSq_const_of_equal_squares A A c ω rfl t]
  ring

end ProjectionPhysics.NormalCompensation
