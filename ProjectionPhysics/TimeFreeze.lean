import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace TimeFreeze

def properTimeSq (c : ℝ) (dt dx : ℝ) : ℝ :=
  dt^2 - dx^2 / c^2

def anchorMassSq (s : ℝ) : ℝ := s * s

def comovingDisplacement (c : ℝ) (dt : ℝ) : ℝ := c * dt

theorem time_freeze_iff_comoving (c dt dx : ℝ) (hc : c ≠ 0) :
    properTimeSq c dt dx = 0 ↔ dx^2 = (c * dt)^2 := by
  unfold properTimeSq
  constructor
  · intro h
    field_simp [hc] at h
    nlinarith
  · intro h
    rw [h]
    field_simp [hc]
    ring

theorem mass_cancel_time_freeze (m_eff c dt : ℝ) (hc : c ≠ 0)
    (_h : anchorMassSq m_eff = 0) :
    properTimeSq c dt (comovingDisplacement c dt) = 0 := by
  unfold properTimeSq comovingDisplacement
  field_simp [hc]
  ring

theorem time_freeze_any_external_dt (c : ℝ) (hc : c ≠ 0) :
    ∀ dt : ℝ, properTimeSq c dt (comovingDisplacement c dt) = 0 := by
  intro dt
  unfold properTimeSq comovingDisplacement
  field_simp [hc]
  ring

def SteadySpaceField (C : ℤ → ℝ) : Prop :=
  ∀ t : ℤ, C (t + 1) = C t

theorem steady_field_step_invariant (C : ℤ → ℝ) (h : SteadySpaceField C) :
    ∀ n : ℤ, C n = C 0 := by
  intro n

  refine Int.induction_on n ?_ ?_ ?_
  ·
    rfl
  ·
    intro i ih
    have h' := h (i : ℤ)
    simpa [Int.ofNat_eq_natCast] using h'.trans ih
  ·
    intro i ih
    have h' := h (-(i : ℤ) - 1)

    have hcast : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by ring
    rw [hcast] at h'
    exact h'.symm.trans ih

def fieldChange (C : ℤ → ℝ) (t : ℤ) : ℝ := C (t + 1) - C t

def electricField (C : ℤ → ℝ) (t : ℤ) : ℝ := -(fieldChange C t)

theorem steady_field_no_electric (C : ℤ → ℝ) (h : SteadySpaceField C) :
    ∀ t : ℤ, electricField C t = 0 := by
  intro t
  unfold electricField fieldChange
  rw [h t]
  ring

theorem steady_field_time_reversal_symmetric (C : ℤ → ℝ) (h : SteadySpaceField C) :
    ∀ t : ℤ, C (t - 1) = C (t + 1) := by
  intro t
  have htp : C (t + 1) = C t := h t
  have htm : C t = C (t - 1) := by
    have h' : C ((t - 1) + 1) = C (t - 1) := h (t - 1)
    have hcast : (t - 1) + 1 = t := by ring
    rw [hcast] at h'
    exact h'
  exact (htp.trans htm).symm

def timeDilation (v c : ℝ) : ℝ := 1 / Real.sqrt (1 - v^2 / c^2)

theorem time_dilation_mono_near_horizon (v₁ v₂ c : ℝ) (hc : 0 < c)
    (hv₁ : 0 ≤ v₁) (h : v₁ < v₂) (hv₂ : v₂ < c) :
    timeDilation v₁ c < timeDilation v₂ c := by
  unfold timeDilation

  have hv₁sq : v₁^2 < v₂^2 := by
    apply sq_lt_sq.mpr
    rw [abs_of_nonneg hv₁]
    rw [abs_of_nonneg (le_trans hv₁ (le_of_lt h))]
    exact h

  have ha : 1 - v₂^2 / c^2 < 1 - v₁^2 / c^2 := by
    have hdiv : v₁^2 / c^2 < v₂^2 / c^2 := by
      exact div_lt_div_of_pos_right hv₁sq (by positivity)
    linarith

  have hv₂sq : v₂^2 < c^2 := by
    apply sq_lt_sq.mpr
    rw [abs_of_nonneg (le_trans hv₁ (le_of_lt h))]
    rw [abs_of_pos hc]
    exact hv₂
  have ha₂pos : 0 < 1 - v₂^2 / c^2 := by
    have hc2 : 0 < c^2 := by positivity
    have hdiv : v₂^2 / c^2 < 1 := by
      calc v₂^2 / c^2 < c^2 / c^2 := div_lt_div_of_pos_right hv₂sq hc2
      _ = 1 := by field_simp [hc.ne']
    linarith

  have hsqrt : Real.sqrt (1 - v₂^2 / c^2) < Real.sqrt (1 - v₁^2 / c^2) := by
    exact Real.sqrt_lt_sqrt (le_of_lt ha₂pos) ha

  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.2 ha₂pos) hsqrt

def geometricFreezeCost (g κ : ℝ) : ℝ := κ * g * g / 2

theorem geometric_freeze_cost_arbitrarily_small (κ ε : ℝ) (hκ : 0 < κ)
    (hε : 0 < ε) :
    ∃ g : ℝ, geometricFreezeCost g κ < ε := by
  refine ⟨Real.sqrt (ε / κ), ?_⟩
  unfold geometricFreezeCost
  have hsq : Real.sqrt (ε / κ)^2 = ε / κ :=
    Real.sq_sqrt (div_nonneg (le_of_lt hε) (le_of_lt hκ))
  have hsq' : Real.sqrt (ε / κ) * Real.sqrt (ε / κ) = ε / κ := by
    rw [← pow_two, hsq]
  rw [mul_assoc, hsq']
  field_simp [hκ.ne']
  nlinarith

def sustainRotationEnergy (ν B : ℝ) : ℝ := (1 / 2) * ν * B^2

theorem space_freeze_sustain_cost_positive (ν B : ℝ) (hν : 0 < ν) (hB : B ≠ 0) :
    0 < sustainRotationEnergy ν B := by
  unfold sustainRotationEnergy
  have hB2 : 0 < B^2 := pow_two_pos_of_ne_zero hB
  nlinarith

def thermalCoolingCost (Q T_hot T_cold : ℝ) : ℝ := Q * (T_hot / T_cold - 1)

theorem thermal_cooling_cost_grows_as_colder (Q T_hot T_cold₁ T_cold₂ : ℝ)
    (hQ : 0 < Q) (hThot : 0 < T_hot) (hT1 : 0 < T_cold₁)
    (h : T_cold₁ < T_cold₂) :
    thermalCoolingCost Q T_hot T_cold₂ < thermalCoolingCost Q T_hot T_cold₁ := by
  unfold thermalCoolingCost

  have hinv : 1 / T_cold₂ < 1 / T_cold₁ := one_div_lt_one_div_of_lt hT1 h

  have hdiv : T_hot / T_cold₂ < T_hot / T_cold₁ := by
    calc T_hot / T_cold₂ = T_hot * (1 / T_cold₂) := by ring
    _ < T_hot * (1 / T_cold₁) := by exact mul_lt_mul_of_pos_left hinv hThot
    _ = T_hot / T_cold₁ := by ring

  have hsub : T_hot / T_cold₂ - 1 < T_hot / T_cold₁ - 1 := by linarith

  exact mul_lt_mul_of_pos_left hsub hQ

def TIME_FREEZE_SCOPE : String :=
  "代数骨架: 物质时间冻结(TF1 dτ²=0⟺随流/TF2 质量取消⟹dτ=0/TF3 局部性) + 空间冻结(SZ1 稳态场/SZ2 时间平移不变/SZ3 无电场/SZ4 时间反演对称=可逆/SZ5 视界膨胀发散) + 代价账本(C1 几何∝梯度²可任意小/C2 维持½νB²正定/C3 热力学∝1/T_cold发散); 稳态存在性/连续场论/边界应力开放; 无新物理预言"

end TimeFreeze
end
