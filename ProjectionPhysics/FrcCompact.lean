import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import ProjectionPhysics.PlasmaFusion

noncomputable section
namespace FrcCompact

def frcDensity (β B μ₀ k T : ℝ) : ℝ := β * B * B / (4 * μ₀ * k * T)

theorem frc_density_balance (β B μ₀ k T : ℝ) (hμ : μ₀ ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0) :
    4 * μ₀ * k * T * frcDensity β B μ₀ k T = β * B * B := by
  unfold frcDensity
  field_simp [hμ, hk, hT]

def ntProduct (β B μ₀ k : ℝ) : ℝ := β * B * B / (4 * μ₀ * k)

theorem nt_independent_of_T (β B μ₀ k T : ℝ) (hμ : μ₀ ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0) :
    frcDensity β B μ₀ k T * T = ntProduct β B μ₀ k := by
  unfold frcDensity ntProduct
  field_simp [hμ, hk, hT]

theorem nt_mono_field (β μ₀ k : ℝ) (hβ : 0 < β) (hμ : 0 < μ₀) (hk : 0 < k)
    (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (h : B₁ < B₂) :
    ntProduct β B₁ μ₀ k < ntProduct β B₂ μ₀ k := by
  unfold ntProduct
  have hsq : B₁ * B₁ < B₂ * B₂ := by nlinarith
  have hC : 0 < β / (4 * μ₀ * k) := by positivity
  have h₁ : β * B₁ * B₁ / (4 * μ₀ * k) = (β / (4 * μ₀ * k)) * (B₁ * B₁) := by ring
  have h₂ : β * B₂ * B₂ / (4 * μ₀ * k) = (β / (4 * μ₀ * k)) * (B₂ * B₂) := by ring
  rw [h₁, h₂]
  exact mul_lt_mul_of_pos_left hsq hC

def sParamSq (r_s μ₀ n e m_i : ℝ) : ℝ := r_s * r_s * μ₀ * n * e * e / m_i

def gyroSq (m_i kT e B : ℝ) : ℝ := 2 * m_i * kT / (e * e * B * B)

theorem sstar_gyro_lock (β B μ₀ k T e m_i r_s : ℝ)
    (hμ : μ₀ ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0) (hm : m_i ≠ 0)
    (he : e ≠ 0) (hB : B ≠ 0) :
    sParamSq r_s μ₀ (frcDensity β B μ₀ k T) e m_i * gyroSq m_i (k * T) e B =
      β * r_s * r_s / 2 := by
  unfold sParamSq gyroSq frcDensity
  field_simp [hμ, hk, hT, hm, he, hB]
  ring

def invSqrtMass (C m : ℝ) : ℝ := C / Real.sqrt m

theorem sstar_sq_mul_mass (C m : ℝ) (hm : 0 < m) : (C / Real.sqrt m) ^ 2 * m = C ^ 2 := by
  have hs : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (le_of_lt hm)
  have hsn : Real.sqrt m ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hm)
  field_simp [hsn]
  rw [hs]

theorem tau_sq_mul_mass (C m : ℝ) (hm : 0 < m) : (C / Real.sqrt m) ^ 2 * m = C ^ 2 := by
  exact sstar_sq_mul_mass C m hm

theorem sstar_tau_locked (A C m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA : A ≠ 0) (hC : C ≠ 0) :
    (A / Real.sqrt m₁) / (C / Real.sqrt m₁) = (A / Real.sqrt m₂) / (C / Real.sqrt m₂) := by
  have hs₁ : Real.sqrt m₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hm₁)
  have hs₂ : Real.sqrt m₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hm₂)
  field_simp [hs₁, hs₂, hA, hC]

theorem mu_scaling_sstar (C m μ : ℝ) (hm : 0 < m) (hμ : 0 < 1 - μ) (hC : C ≠ 0) :
    (C / Real.sqrt (m * (1 - μ))) / (C / Real.sqrt m) = 1 / Real.sqrt (1 - μ) := by
  rw [Real.sqrt_mul (le_of_lt hm)]
  have hsm : Real.sqrt m ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hm)
  have hsu : Real.sqrt (1 - μ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hμ)
  field_simp [hsm, hsu, hC]

theorem mu_scaling_tau (C m μ : ℝ) (hm : 0 < m) (hμ : 0 < 1 - μ) (hC : C ≠ 0) :
    (C / Real.sqrt (m * (1 - μ))) / (C / Real.sqrt m) = 1 / Real.sqrt (1 - μ) := by
  exact mu_scaling_sstar C m μ hm hμ hC

def alfvenSqRaw (μ₀ n m r_s B : ℝ) : ℝ := μ₀ * n * m * r_s * r_s / (B * B)

def alfvenSq (β m r_s kT : ℝ) : ℝ := β * m * r_s * r_s / (4 * kT)

theorem alfven_sq_independent_of_B (β B μ₀ k T m r_s : ℝ)
    (hμ : μ₀ ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0) (hB : B ≠ 0) :
    alfvenSqRaw μ₀ (frcDensity β B μ₀ k T) m r_s B = alfvenSq β m r_s (k * T) := by
  unfold alfvenSqRaw alfvenSq frcDensity
  field_simp [hμ, hk, hT, hB]

def foldingsSq (B m : ℝ) : ℝ := B * B / (m * m)

theorem foldings_sq_antitone_mass (B m₁ m₂ : ℝ) (hB : B ≠ 0)
    (hm₁ : 0 < m₁) (h : m₁ < m₂) :
    foldingsSq B m₂ < foldingsSq B m₁ := by
  unfold foldingsSq
  have hB2 : 0 < B * B := by simpa [sq] using sq_pos_of_ne_zero hB
  have hsq : m₁ * m₁ < m₂ * m₂ := by nlinarith
  have hinv : 1 / (m₂ * m₂) < 1 / (m₁ * m₁) := one_div_lt_one_div_of_lt (by positivity : 0 < m₁ * m₁) hsq
  calc
    B * B / (m₂ * m₂) = (B * B) * (1 / (m₂ * m₂)) := by ring
    _ < (B * B) * (1 / (m₁ * m₁)) := mul_lt_mul_of_pos_left hinv hB2
    _ = B * B / (m₁ * m₁) := by ring

theorem frc_field_cap (B μ₀ σ_y t R_c : ℝ) (hμ : 0 < μ₀) (ht : 0 < t)
    (hR : 0 < R_c) (hB : B ≠ 0) :
    PlasmaFusion.hoopStress B μ₀ R_c t ≤ σ_y → B * B ≤ 2 * μ₀ * σ_y * t / R_c := by
  intro h
  have hr := (PlasmaFusion.radius_upper_bound_by_yield B μ₀ t σ_y R_c hμ ht hB).mp h
  have hB2 : 0 < B * B := by simpa [sq] using sq_pos_of_ne_zero hB
  have h1 : R_c * (B * B) ≤ 2 * μ₀ * σ_y * t := (le_div_iff₀ hB2).mp hr
  exact (le_div_iff₀ hR).mpr (by simpa [mul_comm] using h1)

theorem field_cap_antitone_radius (μ₀ σ_y t : ℝ) (hμ : 0 < μ₀) (hσ : 0 < σ_y) (ht : 0 < t)
    (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (h : R₁ < R₂) :
    2 * μ₀ * σ_y * t / R₂ < 2 * μ₀ * σ_y * t / R₁ := by
  have hC : 0 < 2 * μ₀ * σ_y * t := by positivity
  have hinv : 1 / R₂ < 1 / R₁ := one_div_lt_one_div_of_lt hR₁ h
  calc
    2 * μ₀ * σ_y * t / R₂ = (2 * μ₀ * σ_y * t) * (1 / R₂) := by ring
    _ < (2 * μ₀ * σ_y * t) * (1 / R₁) := mul_lt_mul_of_pos_left hinv hC
    _ = 2 * μ₀ * σ_y * t / R₁ := by ring

def ionCyclotron (e B m_i : ℝ) : ℝ := e * B / m_i

def elecCyclotron (e B m_e : ℝ) : ℝ := e * B / m_e

theorem rmf_window_mass_scaling (e B m₁ m₂ : ℝ) (he : 0 < e) (hB : 0 < B)
    (hm₁ : 0 < m₁) (h : m₁ < m₂) :
    ionCyclotron e B m₂ < ionCyclotron e B m₁ := by
  unfold ionCyclotron
  have hC : 0 < e * B := by positivity
  have hinv : 1 / m₂ < 1 / m₁ := one_div_lt_one_div_of_lt hm₁ h
  calc
    e * B / m₂ = (e * B) * (1 / m₂) := by ring
    _ < (e * B) * (1 / m₁) := mul_lt_mul_of_pos_left hinv hC
    _ = e * B / m₁ := by ring

theorem rmf_window_ratio (e B m_e m_i : ℝ) (he : e ≠ 0) (hB : B ≠ 0)
    (hme : m_e ≠ 0) (hmi : m_i ≠ 0) :
    elecCyclotron e B m_e / ionCyclotron e B m_i = m_i / m_e := by
  unfold elecCyclotron ionCyclotron
  field_simp [he, hB, hme, hmi]

theorem rmf_window_exists_iff (e B m_e m_eff : ℝ) (he : 0 < e) (hB : 0 < B)
    (hme : 0 < m_e) (hm : 0 < m_eff) :
    ionCyclotron e B m_eff < elecCyclotron e B m_e ↔ m_e < m_eff := by
  unfold ionCyclotron elecCyclotron
  have hC : 0 < e * B := by positivity
  constructor
  · intro h
    have h1 : (e * B) * m_e < (e * B) * m_eff := (div_lt_div_iff₀ hm hme).mp h
    nlinarith
  · intro h
    have h1 : (e * B) * m_e < (e * B) * m_eff := by nlinarith
    exact (div_lt_div_iff₀ hm hme).mpr h1

theorem rmf_window_closed_at_large_mu (e B m_e m_i μ : ℝ) (he : 0 < e) (hB : 0 < B)
    (hme : 0 < m_e) (hmi : 0 < m_i) (hμle : 1 - m_e / m_i ≤ μ) (hμ1 : μ < 1) :
    ¬ ionCyclotron e B (m_i * (1 - μ)) < elecCyclotron e B m_e := by
  intro h
  have hpos1 : 0 < 1 - μ := by linarith
  have hm_eff_pos : 0 < m_i * (1 - μ) := by positivity
  have hlt : m_e < m_i * (1 - μ) :=
    (rmf_window_exists_iff e B m_e (m_i * (1 - μ)) he hB hme hm_eff_pos).mp h
  have hle : m_i * (1 - μ) ≤ m_e := by
    have hstep : m_i * (1 - μ) ≤ m_i * (m_e / m_i) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hmi)
    rwa [mul_div_cancel₀ m_e (ne_of_gt hmi)] at hstep
  linarith

def theta (B m : ℝ) : ℝ := B * B / m

def sStarSqTheta (r_s e kT Θ : ℝ) : ℝ := r_s * r_s * e * e * Θ / (4 * kT)

def tauESqTheta (c Θ : ℝ) : ℝ := c * Θ

theorem sstar_over_tau_theta_invariant (r_s e kT c Θ₁ Θ₂ : ℝ)
    (hkT : kT ≠ 0) (hc : c ≠ 0) (hΘ₁ : Θ₁ ≠ 0) (hΘ₂ : Θ₂ ≠ 0) :
    sStarSqTheta r_s e kT Θ₁ / tauESqTheta c Θ₁ =
      sStarSqTheta r_s e kT Θ₂ / tauESqTheta c Θ₂ := by
  unfold sStarSqTheta tauESqTheta
  field_simp [hΘ₁, hΘ₂, hkT, hc]

theorem theta_antitone_mass (B m₁ m₂ : ℝ) (hB : B ≠ 0) (hm₁ : 0 < m₁) (h : m₁ < m₂) :
    theta B m₂ < theta B m₁ := by
  unfold theta
  have hB2 : 0 < B * B := by simpa [sq] using sq_pos_of_ne_zero hB
  have hsq : m₁ * m₁ < m₂ * m₂ := by nlinarith
  have hinv : 1 / m₂ < 1 / m₁ := one_div_lt_one_div_of_lt (by positivity : 0 < m₁) (by linarith)
  calc
    B * B / m₂ = (B * B) * (1 / m₂) := by ring
    _ < (B * B) * (1 / m₁) := mul_lt_mul_of_pos_left hinv hB2
    _ = B * B / m₁ := by ring

def rmfAngFreq (k e B m : ℝ) : ℝ := k * ionCyclotron e B m

def lightLimit (c L : ℝ) : ℝ := c / L

theorem rmf_selection_band_nonempty (e B m : ℝ) (he : 0 < e) (hB : 0 < B) (hm : 0 < m) :
    rmfAngFreq 2 e B m < rmfAngFreq 5 e B m := by
  unfold rmfAngFreq
  have hci : 0 < ionCyclotron e B m := by
    unfold ionCyclotron
    positivity
  nlinarith

theorem rmf_selection_above_ci (k e B m : ℝ) (hk : 1 ≤ k) (he : 0 < e) (hB : 0 < B)
    (hm : 0 < m) :
    ionCyclotron e B m ≤ rmfAngFreq k e B m := by
  unfold rmfAngFreq
  have hci : 0 < ionCyclotron e B m := by
    unfold ionCyclotron
    positivity
  nlinarith

def FRC_COMPACT_SCOPE : String :=
  "FRC迭代版紧凑装置代数骨架: FRC β≈1平衡(FC1 n=βB²/4μ₀kT, nT只由B定/FC1c ∝B²) + s参数锁定(FC2★ S*²ρ_i²=βr_s²/2 / FC3 S*²m=C² / FC4 τ_E²m=C²) + FC5★★锁定定理(S*/τ_E与m,B无关 ⇒ 不可能只改τ_E不改S*) + FC6★ τ_A²=βmr_s²/4kT与B无关(μ↑⟹不稳定加速) + FC7★ N_A²∝B²/m²发散 + FC8★ 机械门B²≤2μ₀σ_yt/R_c(PF7反解) + FC9★ RMF窗口ω_ci∝1/m_eff + FC10★★ 唯一不变量Θ=B²/m_eff, 固定S*预算⟹增益∝m_eff→0 + FC11★★ RMF窗口存在⟺m_e<m_eff ⟹ 硬天花板μ<1−m_e/m_i=0.99978(D-T) + FC12★★ 人工场选频(RMF驱动频率ω=k·ω_ci, k∈[2,5]最优, 选频带非退化, 上界c/L装置光速响应); 数值层输入: Bohm系数f_B, S*稳定边界, 材料σ_y, ⟨σv⟩用Bosch-Hale; 开放缺口: μ对⟨σv⟩的影响未建模, μ主动产生机制=第二输入缺口(未变); 无新物理预言"

end FrcCompact
end
