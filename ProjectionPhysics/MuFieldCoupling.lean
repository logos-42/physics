import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import ProjectionPhysics.GravityControl
import ProjectionPhysics.PlasmaDynamics

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
namespace ProjectionPhysics.MuFieldCoupling

open ProjectionPhysics.GravityControl
open PlasmaDynamics

variable {ι : Type} [DecidableEq ι]

def flattenProgress (A : Finset ι) (v v₀ : ι → ℝ) : ℝ :=
  1 - fluctuationEnergy A v / fluctuationEnergy A v₀

theorem flattenProgress_self (A : Finset ι) (v₀ : ι → ℝ)
    (h0 : fluctuationEnergy A v₀ ≠ 0) : flattenProgress A v₀ v₀ = 0 := by
  unfold flattenProgress
  rw [div_self h0, sub_self]

theorem flattenProgress_flat (A : Finset ι) (v v₀ : ι → ℝ)
    (_h0 : fluctuationEnergy A v₀ ≠ 0) (h : fluctuationEnergy A v = 0) :
    flattenProgress A v v₀ = 1 := by
  unfold flattenProgress
  rw [h, zero_div, sub_zero]

theorem flattenProgress_after_flatten (A : Finset ι) (hA : A.Nonempty) (v v₀ : ι → ℝ)
    (h0 : fluctuationEnergy A v₀ ≠ 0) :
    flattenProgress A (flatten A v) v₀ = 1 :=
  flattenProgress_flat A _ v₀ h0 (flatten_kills_energy A hA v)

theorem flattenProgress_antitone (A : Finset ι) (v₁ v₂ v₀ : ι → ℝ)
    (h0 : 0 < fluctuationEnergy A v₀)
    (h : fluctuationEnergy A v₁ < fluctuationEnergy A v₂) :
    flattenProgress A v₂ v₀ < flattenProgress A v₁ v₀ := by
  unfold flattenProgress
  have := div_lt_div_of_pos_right h h0
  linarith

def muAfterFlatten (A : Finset ι) (v₀ v : ι → ℝ) (μ : ℝ) : ℝ :=
  muStep μ (flattenProgress A (flatten A v) v₀)

def muBeforeFlatten (A : Finset ι) (v₀ v : ι → ℝ) (μ : ℝ) : ℝ :=
  muStep μ (flattenProgress A v v₀)

theorem muAfterFlatten_eq_one (A : Finset ι) (hA : A.Nonempty) (v₀ v : ι → ℝ)
    (μ : ℝ) (h0 : fluctuationEnergy A v₀ ≠ 0) :
    muAfterFlatten A v₀ v μ = 1 := by
  unfold muAfterFlatten
  rw [flattenProgress_after_flatten A hA v v₀ h0, muStep_full_gain]

theorem mu_order_gap (μ η₁ η₂ : ℝ) :
    muStep μ η₁ - muStep μ η₂ = (η₁ - η₂) * (1 - μ) := by
  unfold muStep
  ring

theorem mu_order_difference (A : Finset ι) (hA : A.Nonempty) (v₀ v : ι → ℝ)
    (μ : ℝ) (h0 : fluctuationEnergy A v₀ ≠ 0) :
    muAfterFlatten A v₀ v μ - muBeforeFlatten A v₀ v μ =
      (1 - μ) * (1 - flattenProgress A v v₀) := by
  unfold muAfterFlatten muBeforeFlatten
  rw [flattenProgress_after_flatten A hA v v₀ h0]
  rw [mu_order_gap]
  ring

theorem mu_order_matters :
    muAfterFlatten ({0, 1} : Finset (Fin 2)) ![1, 0] ![1, 0] 0 ≠
      muBeforeFlatten ({0, 1} : Finset (Fin 2)) ![1, 0] ![1, 0] 0 := by
  have hA : ({0, 1} : Finset (Fin 2)).Nonempty := ⟨0, by simp⟩
  have h0 : fluctuationEnergy ({0, 1} : Finset (Fin 2)) ![1, 0] ≠ 0 := by
    simp [fluctuationEnergy, regionMean]
    norm_num
  have hL := muAfterFlatten_eq_one ({0, 1} : Finset (Fin 2)) hA ![1, 0] ![1, 0] 0 h0
  have hR : muBeforeFlatten ({0, 1} : Finset (Fin 2)) ![1, 0] ![1, 0] 0 = 0 := by
    unfold muBeforeFlatten
    have hp : flattenProgress ({0, 1} : Finset (Fin 2)) ![1, 0] ![1, 0] = 0 :=
      flattenProgress_self _ _ h0
    rw [hp]
    unfold muStep
    ring
  rw [hL, hR]
  norm_num

theorem full_gain_iff_zero_cost (A : Finset ι) (v v₀ : ι → ℝ) (κ : ℝ)
    (h0 : fluctuationEnergy A v₀ ≠ 0) (hκ : κ ≠ 0) :
    flattenProgress A v v₀ = 1 ↔ flattenCost A v κ = 0 := by
  constructor
  · intro h
    unfold flattenProgress at h
    have hq : fluctuationEnergy A v / fluctuationEnergy A v₀ = 0 := by linarith
    have hQ : fluctuationEnergy A v = 0 := (div_eq_zero_iff.mp hq).resolve_right h0
    exact (flattenCost_eq_zero_iff A v κ hκ).mpr
      ((fluctuationEnergy_eq_zero_iff A v).mp hQ)
  · intro h
    exact flattenProgress_flat A v v₀ h0
      ((fluctuationEnergy_eq_zero_iff A v).mpr ((flattenCost_eq_zero_iff A v κ hκ).mp h))

theorem rmf_margin_strictly_decreasing (m_i μ η : ℝ) (hmi : 0 < m_i)
    (hμ : μ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ n : ℕ, m_i * (1 - muChain μ η (n + 1)) < m_i * (1 - muChain μ η n) := by
  intro n
  have hlt := muChain_strict_mono μ η hμ hη0 hη1 n
  nlinarith [hmi]

theorem mu_scaling_well_defined (μ η : ℝ) (hμ : μ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ n : ℕ, 0 < 1 - muChain μ η n := by
  intro n
  have hlt := muChain_lt_one μ η hμ hη0 hη1 n
  linarith

theorem mu_scaling_strictly_increasing (μ η : ℝ) (hμ : μ < 1) (hη0 : 0 < η)
    (hη1 : η < 1) :
    ∀ n : ℕ,
      1 / Real.sqrt (1 - muChain μ η (n + 1)) > 1 / Real.sqrt (1 - muChain μ η n) := by
  intro n
  have hpos_n : 0 < 1 - muChain μ η n := mu_scaling_well_defined μ η hμ hη0 hη1 n
  have hpos_n1 : 0 < 1 - muChain μ η (n + 1) :=
    mu_scaling_well_defined μ η hμ hη0 hη1 (n + 1)
  have hlt : 1 - muChain μ η (n + 1) < 1 - muChain μ η n := by
    have := muChain_strict_mono μ η hμ hη0 hη1 n
    linarith
  have hsqrt : Real.sqrt (1 - muChain μ η (n + 1)) < Real.sqrt (1 - muChain μ η n) :=
    Real.sqrt_lt_sqrt (le_of_lt hpos_n1) hlt
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hpos_n1) hsqrt

theorem rmf_window_threshold_iff (m_e m_i μ η : ℝ) (n : ℕ) :
    (1 - m_e / m_i ≤ muChain μ η n ↔ (1 - η) ^ n * (1 - μ) ≤ m_e / m_i) := by
  rw [muChain_closed_form]
  constructor <;> intro h <;> linarith

def MU_FIELD_COUPLING_SCOPE : String :=
  "μ↔场控制桥: 增益=抹平进展 η=1−Q_A(v)/Q_A(v₀)(TD11) + 抹平一次⟹η=1⟹μ一步到1(TD12,复用GCA2c) + Q与η反向(TD13) + 顺序差=(1−μ)(1−η_before)(TD15/TD16) + 不可交换见证:先抹平后更新μ'=1 vs 先更新后抹平μ'=0(Fin2,TD17) + 满增益⟺零代价⟺区域已平坦(TD18) + FRC接缝(TD19 窗口余量单调收窄/TD20 锁定因子良定义+单调增/TD21 窗口关闭步判据); GCA6(两抹平算子)与本模块(抹平vs μ更新)是两种不同来源的不可交换; 缺口移动(不是消失): η物理来源⟹抹平功率来源; 无新物理预言"

end ProjectionPhysics.MuFieldCoupling
