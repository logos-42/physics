import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace PlasmaAntiGravity

def qChargeWeight (Z m : ℝ) : ℝ := Z^2 / Real.sqrt m

theorem q_weight_antitone_in_mass (Z m₁ m₂ : ℝ) (hZ : Z ≠ 0) (hm₁ : 0 < m₁)
    (hm : m₁ < m₂) :
    qChargeWeight Z m₂ < qChargeWeight Z m₁ := by
  unfold qChargeWeight

  have hsqrt : Real.sqrt m₁ < Real.sqrt m₂ := Real.sqrt_lt_sqrt (le_of_lt hm₁) hm

  have hdiv : 1 / Real.sqrt m₂ < 1 / Real.sqrt m₁ :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hm₁) hsqrt

  simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hdiv (sq_pos_of_ne_zero hZ)

def magField (C : ℤ → ℤ → ℝ) (t x : ℤ) : ℝ := C t (x + 1) - C t x

def twoStreamField (C₁ C₂ : ℤ → ℤ → ℝ) (t x : ℤ) : ℝ := C₁ t x + C₂ t x

theorem magnetic_field_additive (C₁ C₂ : ℤ → ℤ → ℝ) :
    ∀ t x : ℤ, magField (twoStreamField C₁ C₂) t x =
      magField C₁ t x + magField C₂ t x := by
  intro t x
  unfold magField twoStreamField
  ring

theorem steady_C_steady_B (C : ℤ → ℤ → ℝ) (h : ∀ t x : ℤ, C (t + 1) x = C t x) :
    ∀ t x : ℤ, magField C (t + 1) x = magField C t x := by
  intro t x
  unfold magField
  rw [h t (x + 1), h t x]

def cuMeanAnchor (x s₆₃ s₆₅ : ℝ) : ℝ := x * s₆₃ + (1 - x) * s₆₅

theorem mean_anchor_between (x s₆₃ s₆₅ : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h : s₆₅ ≤ s₆₃) :
    s₆₅ ≤ cuMeanAnchor x s₆₃ s₆₅ ∧ cuMeanAnchor x s₆₃ s₆₅ ≤ s₆₃ := by
  unfold cuMeanAnchor
  constructor <;> nlinarith

theorem anti_gravity_cancels_any_mixture (x s₆₃ s₆₅ μ : ℝ) (hμ : μ = 1) :
    cuMeanAnchor x (s₆₃ * (1 - μ)) (s₆₅ * (1 - μ)) = 0 := by
  unfold cuMeanAnchor
  rw [hμ]
  ring

def properTimeSq (c : ℝ) (dt dx : ℝ) : ℝ := dt^2 - dx^2 / c^2

def comovingDisplacement (c : ℝ) (dt : ℝ) : ℝ := c * dt

theorem comoving_dtau_zero (c : ℝ) (dt : ℝ) (hc : c ≠ 0) :
    properTimeSq c dt (comovingDisplacement c dt) = 0 := by
  unfold properTimeSq comovingDisplacement
  field_simp [hc]
  ring

theorem q_ratio_more_extreme_for_larger_mass_ratio (m₁ m₂ m₃ m₄ : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (h : m₂ / m₁ < m₄ / m₃) :
    Real.sqrt (m₃ / m₄) < Real.sqrt (m₁ / m₂) := by

  have hcross : m₂ * m₃ < m₄ * m₁ := by
    field_simp [hm₁.ne', hm₃.ne'] at h
    simpa [mul_comm] using h

  have hdiv : m₃ / m₄ < m₁ / m₂ := by
    field_simp [hm₂.ne', hm₄.ne']
    simpa [mul_comm] using hcross

  exact Real.sqrt_lt_sqrt (le_of_lt (div_pos hm₃ hm₄)) hdiv

def PLASMA_ANTIGRAVITY_SCOPE : String :=
  "代数骨架: 等离子体锚定权重 q=Z²/√m(PA1 反单调 PA2) + 双流形叠加(PA3 磁场线性/PA4 时变磁场⟹时变空间场) + 配比调控(PA5 凸组合/PA6 μ=1任意配比归零) + 体积为零目标(PA7 随流dτ=0) + 各向异性(PA8 质量比⟹q比); 等离子体双流形⟹反引力=解释层, μ主动机制=第二输入缺口, 无新物理预言"

end PlasmaAntiGravity
end
