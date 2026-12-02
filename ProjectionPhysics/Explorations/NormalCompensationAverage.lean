import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.NormalCompensation
import ProjectionPhysics.Explorations.PlanarVelocityAverage
import ProjectionPhysics.Explorations.AveragedWeightBridge

open MeasureTheory

namespace ProjectionPhysics.NormalCompensationAverage

open ProjectionPhysics
open ProjectionPhysics.NormalCompensation
open ProjectionPhysics.PlanarVelocityAverage
open ProjectionPhysics.AveragedWeightBridge
open ProjectionPhysics.CompactFiberSpectrumValidation

noncomputable def timeAverage (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, f t

lemma timeAverage_const (B T : ℝ) (hT : T ≠ 0) :
    timeAverage (fun _ : ℝ => B) T = B := by
  unfold timeAverage
  simp [hT]

lemma integral_cos_sq_full (A ω : ℝ) (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (A * Real.cos (ω * t)) ^ 2) =
      (2 * Real.pi / ω) * (A ^ 2 / 2) := by
  have h := meanSquare_cos A ω hω
  unfold meanSquare at h
  have hT : (2 * Real.pi / ω) ≠ 0 := period_ne_zero hω
  field_simp [hω, Real.pi_ne_zero] at h ⊢
  simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using h

lemma integral_sin_sq_full (A ω : ℝ) (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (A * Real.sin (ω * t)) ^ 2) =
      (2 * Real.pi / ω) * (A ^ 2 / 2) := by
  have h := meanSquare_sin A ω hω
  unfold meanSquare at h
  have hT : (2 * Real.pi / ω) ≠ 0 := period_ne_zero hω
  field_simp [hω, Real.pi_ne_zero] at h ⊢
  simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using h

theorem normalSq_average (Ax Ay c ω : ℝ) (hω : ω ≠ 0) :
    timeAverage (normalSqFromSpeed Ax Ay c ω) (2 * Real.pi / ω) =
      c ^ 2 - Ax ^ 2 / 2 - Ay ^ 2 / 2 := by
  let T : ℝ := 2 * Real.pi / ω
  have hT : T ≠ 0 := by
    dsimp [T]
    exact period_ne_zero hω
  unfold timeAverage
  unfold normalSqFromSpeed
  have hconst : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume (0 : ℝ) T :=
    continuous_const.intervalIntegrable _ _
  have hcos_cont : Continuous (fun t : ℝ => (Ax * Real.cos (ω * t)) ^ 2) := by fun_prop
  have hsin_cont : Continuous (fun t : ℝ => (Ay * Real.sin (ω * t)) ^ 2) := by fun_prop
  have hcos : IntervalIntegrable (fun t : ℝ => (Ax * Real.cos (ω * t)) ^ 2) volume (0 : ℝ) T :=
    hcos_cont.intervalIntegrable _ _
  have hsin : IntervalIntegrable (fun t : ℝ => (Ay * Real.sin (ω * t)) ^ 2) volume (0 : ℝ) T :=
    hsin_cont.intervalIntegrable _ _
  dsimp [T] at hconst hcos hsin ⊢
  rw [intervalIntegral.integral_sub (hconst.sub hcos) hsin]
  rw [intervalIntegral.integral_sub hconst hcos]
  rw [integral_cos_sq_full Ax ω hω, integral_sin_sq_full Ay ω hω]
  simp
  field_simp [hω, Real.pi_ne_zero]

noncomputable def effectiveNormalSq (Ax Ay c : ℝ) : ℝ :=
  c ^ 2 - Ax ^ 2 / 2 - Ay ^ 2 / 2

theorem effectiveNormalSq_eq_average (Ax Ay c ω : ℝ) (hω : ω ≠ 0) :
    effectiveNormalSq Ax Ay c =
      timeAverage (normalSqFromSpeed Ax Ay c ω) (2 * Real.pi / ω) := by
  unfold effectiveNormalSq
  rw [normalSq_average Ax Ay c ω hω]

noncomputable def effectiveDenominator (Ax Ay c : ℝ) : ℝ :=
  effectiveNormalSq Ax Ay c - Ax ^ 2 / 2

theorem effectiveDenominator_eq (Ax Ay c : ℝ) :
    effectiveDenominator Ax Ay c = c ^ 2 - Ax ^ 2 - Ay ^ 2 / 2 := by
  unfold effectiveDenominator effectiveNormalSq
  ring

theorem effectiveWeights_sum (Ax Ay c : ℝ) (hc : c ≠ 0) :
    (Ax ^ 2 / 2) / c ^ 2 + (Ay ^ 2 / 2) / c ^ 2 + effectiveNormalSq Ax Ay c / c ^ 2 = 1 := by
  unfold effectiveNormalSq
  field_simp [pow_ne_zero 2 hc]
  ring

theorem effective_gap_ratio (Ax Ay c : ℝ)
    (hc : c ≠ 0)
    (hden : c ^ 2 - Ax ^ 2 - Ay ^ 2 / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    let w : ThreeDirectionWeights :=
      { wx := (Ax ^ 2 / 2) / c ^ 2
        wy := (Ay ^ 2 / 2) / c ^ 2
        wz := effectiveNormalSq Ax Ay c / c ^ 2 }
    (energyY w l - energyX w l) / (energyZ w l - energyX w l) =
      ((Ay ^ 2 - Ax ^ 2) / 2) / (c ^ 2 - Ax ^ 2 - Ay ^ 2 / 2) := by
  dsimp only
  let w : ThreeDirectionWeights :=
    { wx := (Ax ^ 2 / 2) / c ^ 2
      wy := (Ay ^ 2 / 2) / c ^ 2
      wz := effectiveNormalSq Ax Ay c / c ^ 2 }
  have hwden : w.wz - w.wx ≠ 0 := by
    dsimp [w]
    unfold effectiveNormalSq
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hrewrite :
        (c ^ 2 - Ax ^ 2 / 2 - Ay ^ 2 / 2) / c ^ 2 - (Ax ^ 2 / 2) / c ^ 2 =
          (c ^ 2 - Ax ^ 2 - Ay ^ 2 / 2) / c ^ 2 := by
      ring_nf
    rw [hrewrite]
    exact div_ne_zero hden hc2
  have h := gap_ratio w l hwden hgap
  rw [h]
  dsimp [w]
  unfold effectiveNormalSq
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2, hden]
  ring

theorem effective_gap_ratio_circle (A c : ℝ)
    (hc : c ≠ 0)
    (hden : c ^ 2 - 3 * A ^ 2 / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    let w : ThreeDirectionWeights :=
      { wx := (A ^ 2 / 2) / c ^ 2
        wy := (A ^ 2 / 2) / c ^ 2
        wz := effectiveNormalSq A A c / c ^ 2 }
    (energyY w l - energyX w l) / (energyZ w l - energyX w l) = 0 := by
  have hden' : c ^ 2 - A ^ 2 - A ^ 2 / 2 ≠ 0 := by
    simpa [show c ^ 2 - A ^ 2 - A ^ 2 / 2 = c ^ 2 - 3 * A ^ 2 / 2 by ring] using hden
  have h := effective_gap_ratio A A c hc hden' l hgap
  dsimp only at h ⊢
  rw [h]
  ring

end ProjectionPhysics.NormalCompensationAverage
