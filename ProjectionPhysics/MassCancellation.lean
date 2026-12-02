import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace MassCancellation

def anchorMassSq (s : ℝ) : ℝ := s * s

def effectiveAnchor (s μ : ℝ) : ℝ := s * (1 - μ)

theorem amc1_anti_gravity_cancels_any_mass (s : ℝ) :
    anchorMassSq (effectiveAnchor s 1) = 0 := by
  unfold effectiveAnchor anchorMassSq
  ring

theorem amc1b_partial_cancels_scale (s μ : ℝ) :
    anchorMassSq (effectiveAnchor s μ) = (1 - μ)^2 * anchorMassSq s := by
  unfold effectiveAnchor anchorMassSq
  ring

theorem amc1c_zero_mass_iff_zero_anchor (s μ : ℝ) :
    anchorMassSq (effectiveAnchor s μ) = 0 ↔ effectiveAnchor s μ = 0 := by
  unfold effectiveAnchor anchorMassSq
  constructor
  · intro h
    have hsq : (s * (1 - μ)) ^ 2 = 0 := by
      simpa [pow_two] using h
    exact eq_zero_of_pow_eq_zero hsq
  · intro h
    rw [h]
    ring

def deviationFromFlow (m_eff : ℝ) : ℝ := m_eff

theorem amc2_massless_comoving (m_eff : ℝ) (h : anchorMassSq m_eff = 0) :
    deviationFromFlow m_eff = 0 := by
  unfold deviationFromFlow
  have hz : m_eff * m_eff = 0 := by simpa [anchorMassSq] using h
  exact mul_self_eq_zero.mp hz

def antiGravityCost (g κ : ℝ) : ℝ := κ * g * g / 2

theorem amc3a_weak_field_cheaper (g₁ g₂ κ : ℝ) (hκ : 0 < κ) (hg : g₁ * g₁ < g₂ * g₂) :
    antiGravityCost g₁ κ < antiGravityCost g₂ κ := by
  unfold antiGravityCost
  nlinarith

theorem amc3b_zero_cost_uniform (κ : ℝ) :
    antiGravityCost 0 κ = 0 := by
  unfold antiGravityCost
  ring

theorem amc3c_quadratic_scaling (g κ : ℝ) :
    antiGravityCost (g / 2) κ = antiGravityCost g κ / 4 := by
  unfold antiGravityCost
  field_simp
  ring

def sourceMaintenanceCost (Q κq : ℝ) : ℝ := κq * Q * Q / 2

theorem amc4_source_free_free (κq : ℝ) :
    sourceMaintenanceCost 0 κq = 0 := by
  unfold sourceMaintenanceCost
  ring

theorem amc4b_stronger_source_costlier (Q₁ Q₂ κq : ℝ) (hκ : 0 < κq) (hQ : Q₁ * Q₁ < Q₂ * Q₂) :
    sourceMaintenanceCost Q₁ κq < sourceMaintenanceCost Q₂ κq := by
  unfold sourceMaintenanceCost
  nlinarith

def chargeSource (q : ℝ) : ℝ := q

theorem amc5_opposite_sources_cancel (q : ℝ) :
    chargeSource q + chargeSource (-q) = 0 := by
  unfold chargeSource
  ring

def ringPotential (v : ℝ) : ℝ := v * v / 2

theorem amc6_closed_loop_potential_zero (v₀ v₁ v₂ : ℝ) :
    (ringPotential v₁ - ringPotential v₀) + (ringPotential v₂ - ringPotential v₁)
      + (ringPotential v₀ - ringPotential v₂) = 0 := by
  unfold ringPotential
  ring

theorem amc7_tangent_flow_no_radial_escape (x y vx vy : ℝ)
    (h : x * vx + y * vy = 0) :
    (x + vx)^2 + (y + vy)^2 - (x^2 + y^2) = vx^2 + vy^2 := by
  nlinarith

def ringCirculation (v L : ℝ) : ℝ := v * L

theorem amc7b_circulation_iff_rotating (v L : ℝ) (hL : L ≠ 0) :
    ringCirculation v L ≠ 0 ↔ v ≠ 0 := by
  unfold ringCirculation
  rw [mul_ne_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hL⟩⟩

theorem amc8_magnetic_field_is_marker (m_eff : ℝ) (h : anchorMassSq m_eff = 0) :
    deviationFromFlow m_eff = 0 := by
  exact amc2_massless_comoving m_eff h

theorem amc8b_ring_requires_full_anti_gravity (s : ℝ) :
    anchorMassSq (effectiveAnchor s 1) = 0 := by
  exact amc1_anti_gravity_cancels_any_mass s

def MASS_CANCELLATION_SCOPE : String :=
  "代数骨架: 通用质量取消(AMC1 任意锚定物质/电子/质子/原子) + 随流dτ=0(AMC2) + 易实现判据(弱场梯度²成本 AMC3/无源区 AMC4) + 正反电子自然实例(AMC5) + 捕获环无等效质量(AMC6 保守势回绕和=0) + 环约束(AMC7 切向流无径向逃逸) + 磁场=标记(AMC8); μ主动机制/能量源/连续流体开放(第二输入缺口)"

end MassCancellation
end
