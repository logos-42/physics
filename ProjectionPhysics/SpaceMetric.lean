import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

noncomputable section
open Matrix

namespace SpaceMetric

abbrev Spacetime : Type := Fin 2 → ℝ

def metric (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ 1, 0; 0, -1 / c^2 ]

def properTimeSq (c : ℝ) (dt dx : ℝ) : ℝ :=
  dt^2 - dx^2 / c^2

def deviationFromSpaceFlow (c : ℝ) (dt dx : ℝ) : ℝ :=
  dx / dt - c

theorem photon_proper_time_zero (c : ℝ) (dt dx : ℝ)
    (hc : c ≠ 0) (h : dx = c * dt) :
    properTimeSq c dt dx = 0 := by
  unfold properTimeSq
  rw [h]
  field_simp [hc]
  ring

theorem massive_proper_time_positive (c : ℝ) (dt dx : ℝ)
    (hc : c ≠ 0) (h : |dx| < |c * dt|) :
    0 < properTimeSq c dt dx := by
  unfold properTimeSq

  have hsq : dx^2 < (c * dt)^2 := by
    exact sq_lt_sq.mpr h

  have hc2 : c^2 ≠ 0 := pow_ne_zero 2 hc
  have hnum : 0 < c^2 * dt^2 - dx^2 := by
    have : (c * dt)^2 = c^2 * dt^2 := by ring
    rw [← this]
    linarith [hsq]
  have hc2pos : 0 < c^2 := sq_pos_of_ne_zero hc
  have hrewrite : dt^2 - dx^2 / c^2 = (c^2 * dt^2 - dx^2) / c^2 := by
    field_simp [hc2]
  rw [hrewrite]
  exact div_pos hnum hc2pos

theorem photon_comoving_zero_deviation (c : ℝ) (dt dx : ℝ)
    (hc : c ≠ 0) (hdt : dt ≠ 0) (h : deviationFromSpaceFlow c dt dx = 0) :
    properTimeSq c dt dx = 0 := by
  unfold deviationFromSpaceFlow at h

  have hdx : dx = c * dt := by
    field_simp [hdt] at h
    linarith
  exact photon_proper_time_zero c dt dx hc hdx

theorem mass_implies_deviation_from_flow (c : ℝ) (dt dx : ℝ)
    (hc : c ≠ 0) (h : 0 < properTimeSq c dt dx) :
    dx ≠ c * dt := by

  intro hdx
  have hz : properTimeSq c dt dx = 0 := photon_proper_time_zero c dt dx hc hdx
  linarith

theorem deviation_implies_mass (c : ℝ) (dt dx : ℝ)
    (hc : c ≠ 0) (h : |dx| < |c * dt|) :
    0 < properTimeSq c dt dx :=
  massive_proper_time_positive c dt dx hc h

theorem massive_deviation_positive_time (c : ℝ) (dt dx : ℝ)
    (hc : c ≠ 0) (_hdt : dt ≠ 0)
    (_hu : deviationFromSpaceFlow c dt dx ≠ 0) (h : |dx| < |c * dt|) :
    0 < properTimeSq c dt dx := by
  exact massive_proper_time_positive c dt dx hc h

theorem proper_time_eq_metric (c : ℝ) (dt dx : ℝ) :
    properTimeSq c dt dx =
      (metric c) ⟨0, by decide⟩ ⟨0, by decide⟩ * dt^2 +
      (metric c) ⟨0, by decide⟩ ⟨1, by decide⟩ * (dt * dx) +
      (metric c) ⟨1, by decide⟩ ⟨0, by decide⟩ * (dt * dx) +
      (metric c) ⟨1, by decide⟩ ⟨1, by decide⟩ * dx^2 := by
  unfold properTimeSq metric
  simp
  ring

theorem metric_det (c : ℝ) (_hc : c ≠ 0) :
    (metric c) ⟨0, by decide⟩ ⟨0, by decide⟩ *
      (metric c) ⟨1, by decide⟩ ⟨1, by decide⟩ -
    (metric c) ⟨0, by decide⟩ ⟨1, by decide⟩ *
      (metric c) ⟨1, by decide⟩ ⟨0, by decide⟩ =
    -1 / c^2 := by
  unfold metric
  simp

theorem proper_time_dilation (θ : ℝ) (dt : ℝ) :
    dt^2 * (1 - Real.tanh θ ^ 2) = dt^2 / Real.cosh θ ^ 2 := by
  have h : 1 - Real.tanh θ ^ 2 = 1 / Real.cosh θ ^ 2 := by
    have hcosh : Real.cosh θ ≠ 0 := Real.cosh_pos θ |>.ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
    rw [Real.cosh_sq_sub_sinh_sq]
  rw [h]
  ring

def deviationVelocity (c : ℝ) (θ : ℝ) : ℝ := c * Real.tanh θ

end SpaceMetric

end
