import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace PlasmaDynamics

def ringPotential (v : ℝ) : ℝ := v * v / 2

def ringCirculation (v L : ℝ) : ℝ := v * L

theorem closed_loop_potential_zero (v₀ v₁ v₂ : ℝ) :
    (ringPotential v₀ - ringPotential v₁) + (ringPotential v₁ - ringPotential v₂)
      + (ringPotential v₂ - ringPotential v₀) = 0 := by
  unfold ringPotential
  ring

theorem dual_ring_circulation_linear (v₁ v₂ L : ℝ) :
    ringCirculation (v₁ + v₂) L = ringCirculation v₁ L + ringCirculation v₂ L := by
  unfold ringCirculation
  ring

theorem counter_rotating_rings_cancel (v L : ℝ) :
    ringCirculation v L + ringCirculation (-v) L = 0 := by
  unfold ringCirculation
  ring

def helixCirculation (vx vy : ℝ) : ℝ := vx * vy

def hasHelicalBoundary (vx vy : ℝ) : Prop := vx ≠ 0 ∧ vy ≠ 0

theorem helical_boundary_iff_circulation_nonzero (vx vy : ℝ) (h : vy ≠ 0) :
    hasHelicalBoundary vx vy ↔ helixCirculation vx vy ≠ 0 := by
  unfold hasHelicalBoundary helixCirculation
  constructor
  · intro hh
    rcases hh with ⟨hx, hy⟩
    exact mul_ne_zero hx hy
  · intro hc
    constructor
    · intro hx0
      apply hc
      simp [hx0]
    · exact h

theorem tangent_flow_no_radial_drift (x y vx vy : ℝ) (h : x * vx + y * vy = 0) :
    (x + vx)^2 + (y + vy)^2 - (x^2 + y^2) = vx^2 + vy^2 := by
  nlinarith

theorem dual_ring_total_potential_zero (v₀ v₁ v₂ w₀ w₁ w₂ : ℝ) :
    ((ringPotential v₀ - ringPotential v₁) + (ringPotential v₁ - ringPotential v₂)
      + (ringPotential v₂ - ringPotential v₀))
    + ((ringPotential w₀ - ringPotential w₁) + (ringPotential w₁ - ringPotential w₂)
      + (ringPotential w₂ - ringPotential w₀)) = 0 := by
  unfold ringPotential
  ring

def anchorMassSq (s : ℝ) : ℝ := s * s

theorem two_step_average_bounded (μ₀ μ₁ : ℝ) (h₀ : |μ₀| ≤ 1) (h₁ : |μ₁| ≤ 1) :
    |(μ₀ + μ₁) / 2| ≤ 1 := by
  have hsum : |μ₀ + μ₁| ≤ 2 := by
    calc |μ₀ + μ₁| ≤ |μ₀| + |μ₁| := abs_add_le μ₀ μ₁
    _ ≤ 2 := by linarith
  rw [abs_div]
  norm_num
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  simpa using hsum

theorem mass_zero_at_mu_one (s : ℝ) : anchorMassSq (s * (1 - 1)) = 0 := by
  unfold anchorMassSq
  ring

theorem mass_positive_below_one (s μ : ℝ) (hs : s ≠ 0) (hμ : μ ≠ 1) :
    anchorMassSq (s * (1 - μ)) ≠ 0 := by
  unfold anchorMassSq
  intro h
  have hz : s * (1 - μ) = 0 := mul_self_eq_zero.mp h
  rcases mul_eq_zero.mp hz with hs' | hmu
  · exact hs hs'
  · apply hμ
    exact (sub_eq_zero.mp hmu).symm

def smoothCost (κ g : ℝ) : ℝ := κ * g * g / 2

def rotInput (ν B : ℝ) : ℝ := ν * B * B / 2

theorem sustain_condition (κ ν g B : ℝ) (h : ν * B * B ≥ κ * g * g) :
    rotInput ν B ≥ smoothCost κ g := by
  unfold rotInput smoothCost
  linarith

theorem rot_energy_grows_with_B (ν B₁ B₂ : ℝ) (hν : 0 < ν) (h : |B₁| < |B₂|) :
    rotInput ν B₁ < rotInput ν B₂ := by
  unfold rotInput
  have hsq : B₁^2 < B₂^2 := sq_lt_sq.mpr h
  nlinarith

def relaxationTime (m_i m_e τ₀ : ℝ) : ℝ := (m_i / m_e) * τ₀

theorem relaxation_ratio_eq_mass_ratio (m_Cu m_H m_e τ₀ : ℝ)
    (hmH : m_H ≠ 0) (hm_e : m_e ≠ 0) (hτ₀ : τ₀ ≠ 0) :
    relaxationTime m_Cu m_e τ₀ / relaxationTime m_H m_e τ₀ = m_Cu / m_H := by
  unfold relaxationTime
  field_simp [hmH, hm_e, hτ₀]

theorem relaxation_time_mono_mass (m₁ m₂ m_e τ₀ : ℝ)
    (hm : m₁ < m₂) (hme : 0 < m_e) (hτ : 0 < τ₀) :
    relaxationTime m₁ m_e τ₀ < relaxationTime m₂ m_e τ₀ := by
  unfold relaxationTime
  have hdiv : m₁ / m_e < m₂ / m_e := div_lt_div_of_pos_right hm hme
  exact mul_lt_mul_of_pos_right hdiv hτ

theorem relaxation_rate_antitone (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (h : τ₁ < τ₂) :
    1 / τ₂ < 1 / τ₁ := one_div_lt_one_div_of_lt hτ₁ h

def tempGapStep (ΔT₀ q : ℝ) (t : ℕ) : ℝ := ΔT₀ * q ^ t

theorem decay_slower_for_larger_q (ΔT₀ q₁ q₂ : ℝ) (hΔ : 0 < ΔT₀) (hq₁ : 0 ≤ q₁)
    (h : q₁ < q₂) :
    ∀ t : ℕ, 1 ≤ t → tempGapStep ΔT₀ q₁ t < tempGapStep ΔT₀ q₂ t := by
  intro t ht
  unfold tempGapStep
  have hpow : q₁ ^ t < q₂ ^ t :=
    pow_lt_pow_left₀ h hq₁ (ne_of_gt (lt_of_lt_of_le zero_lt_one ht))
  exact mul_lt_mul_of_pos_left hpow hΔ

def muStep (μ η : ℝ) : ℝ := μ + η * (1 - μ)

theorem muStep_bounded (μ η : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ muStep μ η ∧ muStep μ η ≤ 1 := by
  unfold muStep
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hμ1) (sub_nonneg.mpr hη1)]

theorem muStep_strict_mono (μ η : ℝ) (hμ : μ < 1) (hη : 0 < η) :
    μ < muStep μ η := by
  unfold muStep
  nlinarith [mul_pos hη (sub_pos.mpr hμ)]

theorem muStep_lt_one (μ η : ℝ) (hμ : μ < 1) (_hη0 : 0 < η) (hη1 : η < 1) :
    muStep μ η < 1 := by
  unfold muStep
  nlinarith [mul_pos (sub_pos.mpr hμ) (sub_pos.mpr hη1)]

theorem muStep_fixed_one (η : ℝ) : muStep 1 η = 1 := by
  unfold muStep
  ring

theorem muStep_full_gain (μ : ℝ) : muStep μ 1 = 1 := by
  unfold muStep
  ring

theorem muStep_overshoot_of_gain_gt_one (μ η : ℝ) (hμ : μ < 1) (hη : 1 < η) :
    1 < muStep μ η := by
  unfold muStep
  nlinarith [mul_pos (sub_pos.mpr hμ) (sub_pos.mpr hη)]

def muChain (μ η : ℝ) : ℕ → ℝ
  | 0 => μ
  | n + 1 => muStep (muChain μ η n) η

theorem muChain_closed_form (μ η : ℝ) : ∀ n : ℕ,
    muChain μ η n = 1 - (1 - η) ^ n * (1 - μ) := by
  intro n
  induction n with
  | zero => simp [muChain]
  | succ k ih =>
    show muStep (muChain μ η k) η = 1 - (1 - η) ^ (k + 1) * (1 - μ)
    rw [ih, pow_succ]
    unfold muStep
    ring

theorem muChain_lt_one (μ η : ℝ) (hμ : μ < 1) (_hη0 : 0 < η) (hη1 : η < 1) :
    ∀ n : ℕ, muChain μ η n < 1 := by
  intro n
  rw [muChain_closed_form]
  have h1μ : 0 < 1 - μ := by linarith
  have hηpos : 0 < 1 - η := by linarith
  have hpow : 0 < (1 - η) ^ n := pow_pos hηpos n
  nlinarith [mul_pos hpow h1μ]

theorem muChain_strict_mono (μ η : ℝ) (hμ : μ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ n : ℕ, muChain μ η n < muChain μ η (n + 1) := by
  intro n
  have hlt : muChain μ η n < 1 := muChain_lt_one μ η hμ hη0 hη1 n
  show muChain μ η n < muStep (muChain μ η n) η
  exact muStep_strict_mono _ _ hlt hη0

theorem muChain_mass_never_zero (s μ η : ℝ) (hs : s ≠ 0)
    (hμ : μ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ n : ℕ, anchorMassSq (s * (1 - muChain μ η n)) ≠ 0 := by
  intro n
  have hlt : muChain μ η n < 1 := muChain_lt_one μ η hμ hη0 hη1 n
  exact mass_positive_below_one s (muChain μ η n) hs (ne_of_lt hlt)

def PLASMA_DYNAMICS_SCOPE : String :=
  "代数骨架: 双流形几何(DR1 闭合回绕和=0/DR2 双环线性+反向抵消/DR3 螺旋边界⟺环量≠0/DR4 切向流无径向漂移/DR5 双环保守) + 时变反引力(TM1 稳定变化两步平均有界/TM2 μ=1归零但μ≠1必正质量/TM3 维持条件旋转输入≥抹平成本/TM4 能量随B²增长) + 三温度弛豫(TE1 τ=质量比×基准/TE2 弛豫比=质量比/TE3 τ单调/TE4 速率反比/TE5 慢弛豫保温差) + μ动力学(TD1 μ↦μ+η(1−μ)有界不超调/TD2 严格推进/TD3 μ=1一步不可达/TD5 满增益一步到/TD7 闭式 1−(1−η)^n(1−μ)/TD8 有限步不可达/TD9 单调/TD10 质量永不归零); η物理来源与μ产生机制=第二输入缺口, 环流MHD未建模, 无新物理预言"

end PlasmaDynamics
end
