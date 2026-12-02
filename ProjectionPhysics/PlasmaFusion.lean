import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace PlasmaFusion

def magPressure (B μ₀ : ℝ) : ℝ := B * B / (2 * μ₀)

theorem mag_pressure_nonneg (B μ₀ : ℝ) (hμ : 0 < μ₀) : 0 ≤ magPressure B μ₀ := by
  unfold magPressure
  exact div_nonneg (by simpa [sq] using sq_nonneg B) (le_of_lt (by positivity : 0 < 2 * μ₀))

theorem confinement_iff_beta_le_one (P B μ₀ : ℝ) (hμ : 0 < μ₀) (hB : B ≠ 0) :
    P ≤ magPressure B μ₀ ↔ P / magPressure B μ₀ ≤ 1 := by
  unfold magPressure
  have h2mu : 0 < 2 * μ₀ := by positivity
  have hB2 : 0 < B * B := by simpa [sq] using sq_pos_of_ne_zero hB
  have hden : 0 < B * B / (2 * μ₀) := div_pos hB2 h2mu

  rw [div_le_iff₀ hden]
  simp

theorem beta_le_one_iff_pressure_bounded (P B μ₀ : ℝ) (hμ : 0 < μ₀) (hB : B ≠ 0) :
    P / magPressure B μ₀ ≤ 1 ↔ P ≤ magPressure B μ₀ := by
  unfold magPressure
  have h2mu : 0 < 2 * μ₀ := by positivity
  have hB2 : 0 < B * B := by simpa [sq] using sq_pos_of_ne_zero hB
  have hden : 0 < B * B / (2 * μ₀) := div_pos hB2 h2mu
  rw [div_le_iff₀ hden]
  simp

theorem required_field_for_confinement (P B μ₀ : ℝ) (hμ : 0 < μ₀) :
    P ≤ magPressure B μ₀ ↔ 2 * μ₀ * P ≤ B * B := by
  unfold magPressure
  rw [le_div_iff₀ (by positivity : 0 < 2 * μ₀)]
  constructor <;> intro h <;> nlinarith

def confForce (B μ₀ A : ℝ) : ℝ := magPressure B μ₀ * A

theorem force_grows_quadratic_in_B (B₁ B₂ μ₀ A : ℝ) (hμ : 0 < μ₀) (hA : 0 < A)
    (h : |B₁| < |B₂|) : confForce B₁ μ₀ A < confForce B₂ μ₀ A := by
  unfold confForce magPressure
  have hsq : B₁ * B₁ < B₂ * B₂ := by simpa [sq] using sq_lt_sq.mpr h
  have hpos : 0 < 2 * μ₀ := by positivity
  have hf : B₁ * B₁ / (2 * μ₀) < B₂ * B₂ / (2 * μ₀) := by
    exact div_lt_div_of_pos_right hsq hpos
  exact mul_lt_mul_of_pos_right hf hA

theorem conf_force_expanded (B μ₀ A : ℝ) :
    confForce B μ₀ A = B * B * A / (2 * μ₀) := by
  unfold confForce magPressure
  ring

def hoopStress (B μ₀ R t : ℝ) : ℝ := magPressure B μ₀ * R / t

theorem hoop_stress_expanded (B μ₀ R t : ℝ) :
    hoopStress B μ₀ R t = B * B * R / (2 * μ₀ * t) := by
  unfold hoopStress magPressure
  ring

theorem stress_mono_radius (B μ₀ t : ℝ) (hμ : 0 < μ₀) (ht : 0 < t) (hB : B ≠ 0)
    (R₁ R₂ : ℝ) (h : R₁ < R₂) :
    hoopStress B μ₀ R₁ t < hoopStress B μ₀ R₂ t := by
  unfold hoopStress magPressure
  have hB2 : 0 < B * B := by simpa [sq] using sq_pos_of_ne_zero hB
  have hP : 0 < B * B / (2 * μ₀) := div_pos hB2 (by positivity)
  have hm : B * B / (2 * μ₀) * R₁ < B * B / (2 * μ₀) * R₂ := by
    exact mul_lt_mul_of_pos_left h hP
  exact div_lt_div_of_pos_right hm ht

theorem stress_mono_field (R t μ₀ : ℝ) (hμ : 0 < μ₀) (hR : 0 < R) (ht : 0 < t)
    (B₁ B₂ : ℝ) (h : |B₁| < |B₂|) :
    hoopStress B₁ μ₀ R t < hoopStress B₂ μ₀ R t := by
  unfold hoopStress magPressure
  have hsq : B₁ * B₁ < B₂ * B₂ := by simpa [sq] using sq_lt_sq.mpr h
  have hpos : 0 < 2 * μ₀ := by positivity
  have hf : B₁ * B₁ / (2 * μ₀) < B₂ * B₂ / (2 * μ₀) := by
    exact div_lt_div_of_pos_right hsq hpos
  have hfm : B₁ * B₁ / (2 * μ₀) * R < B₂ * B₂ / (2 * μ₀) * R := by
    exact mul_lt_mul_of_pos_right hf hR
  exact div_lt_div_of_pos_right hfm ht

theorem radius_upper_bound_by_yield (B μ₀ t σ_y R : ℝ) (hμ : 0 < μ₀) (ht : 0 < t)
    (hB : B ≠ 0) : hoopStress B μ₀ R t ≤ σ_y ↔ R ≤ 2 * μ₀ * σ_y * t / (B * B) := by
  unfold hoopStress magPressure
  constructor <;> intro h
  ·
    have hmain : R * (B * B) ≤ 2 * μ₀ * σ_y * t := by

      rw [show B * B / (2 * μ₀) * R / t = (B * B * R) / (2 * μ₀ * t) by ring] at h
      have hdiv := (div_le_iff₀ (by positivity : 0 < 2 * μ₀ * t)).mp h

      nlinarith

    have hB2pos : 0 < B * B := by simpa [sq] using sq_pos_of_ne_zero hB
    exact (le_div_iff₀ hB2pos).mpr hmain
  ·
    have hB2pos : 0 < B * B := by simpa [sq] using sq_pos_of_ne_zero hB
    have hmain : R * (B * B) ≤ 2 * μ₀ * σ_y * t := by
      have := mul_le_mul_of_nonneg_right h (le_of_lt hB2pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hB2pos)] at this
    field_simp [hμ.ne', ht.ne', hB]
    nlinarith [hmain, hB2pos]

theorem radius_max_inverse_field_sq (B₁ B₂ μ₀ t σ_y : ℝ) (hμ : 0 < μ₀) (ht : 0 < t)
    (hσ : 0 < σ_y) (hB : 0 < B₁) (h : B₁ < B₂) :
    2 * μ₀ * σ_y * t / (B₂ * B₂) < 2 * μ₀ * σ_y * t / (B₁ * B₁) := by
  have hC : 0 < 2 * μ₀ * σ_y * t := by positivity
  have hB1sq_pos : 0 < B₁ * B₁ := by positivity
  have hsq : B₁ * B₁ < B₂ * B₂ := by nlinarith
  have hinv : 1 / (B₂ * B₂) < 1 / (B₁ * B₁) :=
    one_div_lt_one_div_of_lt hB1sq_pos hsq
  calc
    2 * μ₀ * σ_y * t / (B₂ * B₂) = (2 * μ₀ * σ_y * t) * (1 / (B₂ * B₂)) := by ring
    _ < (2 * μ₀ * σ_y * t) * (1 / (B₁ * B₁)) := mul_lt_mul_of_pos_left hinv hC
    _ = 2 * μ₀ * σ_y * t / (B₁ * B₁) := by ring

def spaceGain (det_in det_out : ℝ) : ℝ := |det_in| / |det_out|

theorem space_compression_gain_gt_one (det_in det_out : ℝ)
    (hout : det_out ≠ 0) (h : |det_in| > |det_out|) :
    1 < spaceGain det_in det_out := by
  unfold spaceGain
  have hpos : 0 < |det_out| := abs_pos.mpr hout

  rw [one_lt_div hpos]
  exact h

theorem space_gain_mono (d₁ d₂ det_out : ℝ) (hout : 0 < det_out)
    (h : |d₁| < |d₂|) : |d₁| / det_out < |d₂| / det_out := by
  exact div_lt_div_of_pos_right h hout

def modForce (B δB μ₀ A : ℝ) : ℝ :=
  ((B + δB) * (B + δB) - B * B) * A / (2 * μ₀)

theorem mod_force_expanded (B δB μ₀ A : ℝ) :
    modForce B δB μ₀ A = (2 * B * δB + δB * δB) * A / (2 * μ₀) := by
  unfold modForce
  ring

theorem mod_force_mono_modulation (B δB₁ δB₂ μ₀ A : ℝ) (hμ : 0 < μ₀) (hA : 0 < A)
    (hB : 0 < B) (h₁ : 0 ≤ δB₁) (h : δB₁ < δB₂) :
    modForce B δB₁ μ₀ A < modForce B δB₂ μ₀ A := by
  unfold modForce
  have hsq : (B + δB₁)^2 < (B + δB₂)^2 := by
    nlinarith
  have hpos : 0 < 2 * μ₀ := by positivity
  have hf : ((B + δB₁) * (B + δB₁) - B * B) < ((B + δB₂) * (B + δB₂) - B * B) := by
    nlinarith
  have hf' : ((B + δB₁) * (B + δB₁) - B * B) * A < ((B + δB₂) * (B + δB₂) - B * B) * A := by
    exact mul_lt_mul_of_pos_right hf hA
  exact div_lt_div_of_pos_right hf' hpos

theorem mod_force_ratio (B δB μ₀ A : ℝ) (hB : B ≠ 0) (hμ : μ₀ ≠ 0)
    (hA : A ≠ 0) :
    modForce B δB μ₀ A / confForce B μ₀ A = 2 * (δB / B) + (δB / B) * (δB / B) := by
  unfold modForce confForce magPressure
  field_simp [hB, hμ, hA]
  ring

def PLASMA_FUSION_SCOPE : String :=
  "工程代数骨架: 磁压平衡(PF1 非负/PF2 约束β≤1⟺P≤P_B/PF3 所需场强B≥√(2μ₀P)) + 约束力(PF4 F=B²A/2μ₀随B²增长) + 环向应力(PF5 σ=B²R/2μ₀t/PF6 应力随R和B单调/PF7 材料屈服⟹半径上限R≤2μ₀σ_yt/B²) + 空间压缩增益(PF8 折叠⟹容量增益>1,借鉴SF2) + 四力调制控制层(PF9 δF=(2BδB+δB²)A/2μ₀,借鉴FM10/GQF2); 材料常数/几何=数值层输入, μ主动机制=第二输入缺口, 无新物理预言"

end PlasmaFusion
end
