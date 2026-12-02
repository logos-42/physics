import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace RelativityDeviation

def galileanDiff (c v : ℝ) : ℝ := c - v

def relativisticDiff (c v : ℝ) : ℝ := (c - v) / (1 - c * v / c^2)

theorem photon_velocity_sum_invariant (c v : ℝ) (hc : c ≠ 0) (hv : v ≠ c) :
    relativisticDiff c v = c := by
  unfold relativisticDiff

  have hcv : c - v ≠ 0 := by
    intro hz
    apply hv
    linarith
  field_simp [hc, hcv]

theorem galilean_vs_relativistic (c v : ℝ) (_hc : c ≠ 0) (_hv : v ≠ c) :
    galileanDiff c v ≠ relativisticDiff c v → v ≠ 0 := by

  intro hneq hzero
  apply hneq
  simp [galileanDiff, relativisticDiff, hzero]

def gammaSq (c v : ℝ) : ℝ := 1 / (1 - v^2 / c^2)

def gammaSqDeviation (c u : ℝ) : ℝ := 1 / (1 - (c - u)^2 / c^2)

theorem gammaSq_eq_deviation_form (c u : ℝ) (_hc : c ≠ 0) :
    gammaSq c (c - u) = gammaSqDeviation c u := by
  unfold gammaSq gammaSqDeviation
  congr 1

theorem photon_gamma_diverges (c : ℝ) (hc : c ≠ 0) :
    1 - (c - 0)^2 / c^2 = 0 := by
  field_simp [hc]
  ring

theorem rest_gamma_one (c : ℝ) (hc : c ≠ 0) :
    1 - (c - c)^2 / c^2 = 1 := by
  field_simp [hc]
  ring

theorem deviation_denominator (c u : ℝ) (hc : c ≠ 0) :
    1 - (c - u)^2 / c^2 = (2 * c * u - u^2) / c^2 := by
  field_simp [hc]
  ring

theorem massive_deviation_positive_denominator (c u : ℝ)
    (hc : 0 < c) (hu : 0 < u) (huc : u < c) :
    0 < 2 * c * u - u^2 := by

  have h2c : 0 < 2 * c - u := by
    nlinarith [huc, hc]
  nlinarith [hu, h2c]

end RelativityDeviation
