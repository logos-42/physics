import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import ProjectionPhysics.FrcCompact

noncomputable section
namespace MoireField

open FrcCompact

theorem density_mono_field (β μ₀ k T B₁ B₂ : ℝ) (hβ : 0 < β) (hμ : 0 < μ₀)
    (hk : 0 < k) (hT : 0 < T) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    frcDensity β B₁ μ₀ k T ≤ frcDensity β B₂ μ₀ k T := by
  unfold frcDensity
  have hsq : B₁ * B₁ ≤ B₂ * B₂ := mul_self_le_mul_self hB₁ hB
  have hnum : β * (B₁ * B₁) ≤ β * (B₂ * B₂) :=
    mul_le_mul_of_nonneg_left hsq (le_of_lt hβ)
  have hden : 0 < 4 * μ₀ * k * T := by positivity
  rw [div_le_div_iff₀ hden hden]
  nlinarith [hnum]

theorem density_sq_form (β μ₀ k T B : ℝ) :
    frcDensity β B μ₀ k T = β / (4 * μ₀ * k * T) * B ^ 2 := by
  unfold frcDensity
  field_simp

def xReq (τ₀ A n : ℝ) : ℝ := (τ₀ * n / A) ^ 2

def tau0 (a D₀ : ℝ) : ℝ := a ^ 2 / D₀

theorem xReq_sq_form (τ₀ A n : ℝ) (hA : A ≠ 0) :
    xReq τ₀ A n = (τ₀ / A) ^ 2 * n ^ 2 := by
  unfold xReq
  field_simp

theorem xReq_mono_density (c n₁ n₂ : ℝ) (hc : 0 < c) (hn₁ : 0 ≤ n₁) (hn : n₁ ≤ n₂) :
    (c * n₁) ^ 2 ≤ (c * n₂) ^ 2 := by
  have hdiff : 0 ≤ c * n₂ - c * n₁ := by nlinarith
  have hsum : 0 ≤ c * n₁ + c * n₂ := by nlinarith
  have hprod : 0 ≤ (c * n₂ - c * n₁) * (c * n₁ + c * n₂) := mul_nonneg hdiff hsum
  nlinarith [hprod]

theorem xReq_mono (τ₀ A n₁ n₂ : ℝ) (hτ₀ : 0 ≤ τ₀) (hA : 0 < A) (hn₁ : 0 ≤ n₁)
    (hn : n₁ ≤ n₂) : xReq τ₀ A n₁ ≤ xReq τ₀ A n₂ := by
  unfold xReq
  have hnum : τ₀ * n₁ ≤ τ₀ * n₂ := mul_le_mul_of_nonneg_left hn hτ₀
  have hle : τ₀ * n₁ / A ≤ τ₀ * n₂ / A := by
    rw [div_le_div_iff₀ hA hA]
    nlinarith [hnum]
  have h1 : 0 ≤ τ₀ * n₁ / A := div_nonneg (mul_nonneg hτ₀ hn₁) (le_of_lt hA)
  have h2 : 0 ≤ τ₀ * n₂ / A :=
    div_nonneg (mul_nonneg hτ₀ (le_trans hn₁ hn)) (le_of_lt hA)
  have hprod : 0 ≤ (τ₀ * n₂ / A - τ₀ * n₁ / A) * (τ₀ * n₂ / A + τ₀ * n₁ / A) :=
    mul_nonneg (sub_nonneg.mpr hle) (add_nonneg h2 h1)
  nlinarith [hprod]

def muWindowOpen (μ m_e m_i : ℝ) : Prop :=
  0 < 1 - μ ∧ m_e / m_i < 1 - μ ∧ 1 - μ < 1

theorem no_admissible_mu_of_low_requirement (X m_e m_i : ℝ) (hdead : X ≤ m_e / m_i) :
    ¬ ∃ μ : ℝ, muWindowOpen μ m_e m_i ∧ 1 - μ ≤ X := by
  rintro ⟨μ, ⟨_, hfloor, _⟩, hle⟩
  linarith

theorem field_ceiling_no_solution (τ₀ A n me mi : ℝ) (hdead : xReq τ₀ A n ≤ me / mi) :
    ¬ ∃ μ : ℝ, muWindowOpen μ me mi ∧ 1 - μ ≤ xReq τ₀ A n :=
  no_admissible_mu_of_low_requirement _ _ _ hdead

theorem feasible_iff_above_floor (X me mi : ℝ) (hfloor : 0 < me / mi)
    (hX : me / mi < X) (hX1 : X < 1) :
    ∃ μ : ℝ, muWindowOpen μ me mi ∧ 1 - μ ≤ X := by
  refine ⟨1 - X, ⟨by linarith, by linarith, by linarith⟩, by linarith⟩

theorem tau0_mono (D₀ a₁ a₂ : ℝ) (hD : 0 < D₀) (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) :
    tau0 a₁ D₀ ≤ tau0 a₂ D₀ := by
  unfold tau0
  have hsq : a₁ * a₁ ≤ a₂ * a₂ := mul_self_le_mul_self (le_of_lt ha₁) ha
  have hden : 0 < D₀ := hD
  rw [div_le_div_iff₀ hden hden]
  nlinarith [hsq]

theorem threshold_inverse_size (A D₀ a₁ a₂ s : ℝ) (hA : 0 < A) (hD : 0 < D₀)
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (hs : 0 ≤ s) :
    (A / tau0 a₂ D₀) * s ≤ (A / tau0 a₁ D₀) * s := by
  have ht : tau0 a₁ D₀ ≤ tau0 a₂ D₀ := tau0_mono D₀ a₁ a₂ hD ha₁ ha
  have ht1 : 0 < tau0 a₁ D₀ := by
    unfold tau0
    positivity
  have hdiv : A / tau0 a₂ D₀ ≤ A / tau0 a₁ D₀ :=
    div_le_div_of_nonneg_left (le_of_lt hA) ht1 ht
  exact mul_le_mul_of_nonneg_right hdiv hs

theorem power_ratio_is_field_ratio_pow4 (c B₁ B₂ : ℝ) (hc : c ≠ 0) (hB₁ : B₁ ≠ 0) :
    (c * B₂ ^ 2) ^ 2 / (c * B₁ ^ 2) ^ 2 = (B₂ / B₁) ^ 4 := by
  field_simp

theorem volume_ratio_is_inverse_pow4 (c B₁ B₂ : ℝ) (hc : c ≠ 0) (hB₁ : B₁ ≠ 0) :
    (c * B₁ ^ 2) ^ 2 / (c * B₂ ^ 2) ^ 2 = (B₁ / B₂) ^ 4 := by
  field_simp

def MOIRE_FIELD_SCOPE : String :=
  "魔角石墨烯场源账本代数骨架: MFC1 场天花板⟹密度天花板(FC1 对 B 单调) " ++
  "+ MFC2 密度↓⟹所需(1−μ)上限↓(劳森 τ 变长, μ 要求变严) " ++
  "+ MFC3 X_req=(τ₀/A)²n² (n∝B²⟹X∝B⁴) " ++
  "+ MFC4★ 死证 X_req≤m_e/m_i⟹∄可行 μ(FC11b 窗口空) " ++
  "+ MFC5★ 组合 低场⟹无解 + MFC5b 可行⟺X_req>m_e/m_i " ++
  "+ MFC6★ 阈值 ∝1/a² (B_death∝1/a: 小装置要求更高场) " ++
  "+ MFC7 功率比=场比⁴(P∝B⁴) / 体积比=场比⁻⁴; 数值层输入: 材料 B_c2(0.12/1.6/10 T), " ++
  "n_s(REBCO 片超流密度 vs 二维), 制冷容量; 开放缺口: μ 主动产生=第二输入缺口(未变), " ++
  "载流/制冷两门未形式化; 无新物理预言"

end MoireField
