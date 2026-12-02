import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.HiddenQFT
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.CriticalHalfSpin

open Complex

theorem log_critical_half : Real.log (Real.sqrt (Real.exp 1)) = 1 / 2 := by
  norm_num [Real.log_sqrt (le_of_lt (Real.exp_pos 1)), Real.log_exp]

theorem inversion_fixed_iff_log_half {r : ℝ} (hr : 0 < r) :
    r = Real.exp 1 / r ↔ Real.log r = 1 / 2 := by
  have hlog_sq : Real.log (r ^ 2) = 2 * Real.log r := by
    rw [pow_two, Real.log_mul (ne_of_gt hr) (ne_of_gt hr)]
    ring
  have hsq_iff_log : r ^ 2 = Real.exp 1 ↔ Real.log r = 1 / 2 := by
    constructor
    · intro hsq
      have hlr : Real.log (r ^ 2) = 1 := by
        rw [hsq, Real.log_exp]
      have h2 : 2 * Real.log r = 1 := by
        rwa [hlog_sq] at hlr
      nlinarith
    · intro hlog
      have hlr : Real.log (r ^ 2) = 1 := by
        rw [hlog_sq, hlog]
        norm_num
      have hexp := congrArg Real.exp hlr
      rw [Real.exp_log (by positivity : 0 < r ^ 2)] at hexp
      exact hexp
  have hdiv : r = Real.exp 1 / r ↔ r * r = Real.exp 1 := by
    exact eq_div_iff (ne_of_gt hr)
  rw [hdiv]
  simpa [pow_two] using hsq_iff_log

theorem critical_sheet_fixed_by_inversion :
    HiddenQFT.criticalSheet = Real.exp 1 / HiddenQFT.criticalSheet := by
  have hpos : 0 < HiddenQFT.criticalSheet := by
    exact lt_trans zero_lt_one HiddenQFT.critical_sheet_gt_one
  have hlog : Real.log HiddenQFT.criticalSheet = 1 / 2 := by
    unfold HiddenQFT.criticalSheet
    exact log_critical_half
  exact (inversion_fixed_iff_log_half hpos).mpr hlog

theorem half_angle_phase_fermionic :
    VibrationStatistics.ClosureFactor
      (fun θ : ℝ => Complex.exp ((θ / 2) * Complex.I)) (-1) := by
  intro θ
  dsimp
  have hθ : (↑(θ + 2 * Real.pi) : ℂ) / 2 = (θ : ℂ) / 2 + (Real.pi : ℂ) := by
    norm_cast
    ring
  rw [hθ]
  rw [show ((θ : ℂ) / 2 + (Real.pi : ℂ)) * Complex.I =
        (θ : ℂ) / 2 * Complex.I + (Real.pi : ℂ) * Complex.I by ring]
  rw [Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem log_e_eq_two_log_critical :
    Real.log (Real.exp 1) = 2 * Real.log (Real.sqrt (Real.exp 1)) := by
  rw [Real.log_exp, log_critical_half]
  norm_num

end ProjectionPhysics.CriticalHalfSpin
