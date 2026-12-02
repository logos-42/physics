import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace SpaceFold

abbrev Mat2R := Matrix (Fin 2) (Fin 2) ℝ

def densityMetric (ρ v c : ℝ) : Mat2R :=
  !![ 1 - v*v/(c*c), v/(c*c); v/(c*c), -ρ*ρ/(c*c) ]

theorem density_metric_unity_is_gordon (v c : ℝ) :
    densityMetric 1 v c = !![ 1 - v*v/(c*c), v/(c*c); v/(c*c), -1/(c*c) ] := by
  unfold densityMetric
  simp

theorem density_metric_det (ρ v c : ℝ) (hc : c ≠ 0) :
    Matrix.det (densityMetric ρ v c) = -ρ*ρ / (c*c) + v*v*(ρ*ρ - 1) / (c*c*c*c) := by
  rw [Matrix.det_fin_two]
  unfold densityMetric
  simp
  field_simp [hc]
  ring

theorem density_metric_det_static (ρ c : ℝ) (hc : c ≠ 0) :
    Matrix.det (densityMetric ρ 0 c) = -ρ*ρ / (c*c) := by
  rw [density_metric_det ρ 0 c hc]
  simp

theorem interior_domain_larger (ρ_in ρ_out c : ℝ)
    (hρ : ρ_out ≥ 0) (h : ρ_out < ρ_in) (hc : c ≠ 0) :
    |Matrix.det (densityMetric ρ_in 0 c)| > |Matrix.det (densityMetric ρ_out 0 c)| := by
  rw [density_metric_det_static ρ_in c hc, density_metric_det_static ρ_out c hc]

  have abs_neg_div_eq (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
      |-(a) / c| = a / c := by
    rw [abs_div, abs_neg]
    simp [abs_of_nonneg ha, abs_of_pos hc]
  have hcc : 0 < c*c := by
    have h' : 0 < c^2 := sq_pos_of_ne_zero hc
    simpa [sq] using h'
  have hin : |-(ρ_in*ρ_in) / (c*c)| = (ρ_in*ρ_in) / (c*c) := by
    exact abs_neg_div_eq (ρ_in*ρ_in) (c*c) (mul_self_nonneg ρ_in) hcc
  have hout : |-(ρ_out*ρ_out) / (c*c)| = (ρ_out*ρ_out) / (c*c) := by
    exact abs_neg_div_eq (ρ_out*ρ_out) (c*c) (mul_self_nonneg ρ_out) hcc

  rw [show (-ρ_in * ρ_in) / (c * c) = -(ρ_in * ρ_in) / (c * c) by ring,
      show (-ρ_out * ρ_out) / (c * c) = -(ρ_out * ρ_out) / (c * c) by ring]
  rw [hin, hout]

  have hs : ρ_out*ρ_out < ρ_in*ρ_in := by
    exact mul_self_lt_mul_self hρ h
  exact div_lt_div_of_pos_right hs hcc

def flowPotential (v : ℝ) : ℝ := v * v / 2

def domainPotentialDifference (v_in v_out : ℝ) : ℝ :=
  flowPotential v_in - flowPotential v_out

theorem potential_difference_eq (v_in v_out : ℝ) :
    domainPotentialDifference v_in v_out = (v_in*v_in - v_out*v_out) / 2 := by
  unfold domainPotentialDifference flowPotential
  ring

theorem potential_difference_sign (v_in v_out : ℝ) (h : |v_out| < |v_in|) :
    0 < domainPotentialDifference v_in v_out := by
  rw [potential_difference_eq]
  have hs : v_out*v_out < v_in*v_in := by
    have hsq : v_out^2 < v_in^2 := by
      exact (sq_lt_sq).mpr h
    simpa [sq] using hsq
  have hdiff : 0 < v_in*v_in - v_out*v_out := sub_pos.mpr hs
  exact div_pos hdiff (by norm_num)

def densityStrain (ρ ρ₀ : ℝ) : ℝ := (ρ - ρ₀) / ρ₀

def compressEnergy (k ρ ρ₀ : ℝ) : ℝ :=
  k * (densityStrain ρ ρ₀)^2 / 2

theorem compress_energy_nonneg (k ρ ρ₀ : ℝ) (hk : 0 ≤ k) :
    0 ≤ compressEnergy k ρ ρ₀ := by
  unfold compressEnergy densityStrain
  have hsq : 0 ≤ ((ρ - ρ₀) / ρ₀)^2 := sq_nonneg _
  exact div_nonneg (mul_nonneg hk hsq) (by norm_num)

theorem compress_energy_zero_at_rest (k ρ₀ : ℝ) :
    compressEnergy k ρ₀ ρ₀ = 0 := by
  unfold compressEnergy densityStrain
  simp

def boundaryEnergy (k ρ_in ρ_out : ℝ) : ℝ :=
  k * ((ρ_in - ρ_out) / ρ_out)^2 / 2

theorem boundary_energy_nonneg (k ρ_in ρ_out : ℝ) (hk : 0 ≤ k) :
    0 ≤ boundaryEnergy k ρ_in ρ_out := by
  unfold boundaryEnergy
  have hsq : 0 ≤ ((ρ_in - ρ_out) / ρ_out)^2 := sq_nonneg _
  exact div_nonneg (mul_nonneg hk hsq) (by norm_num)

theorem boundary_energy_zero_no_difference (k ρ : ℝ) :
    boundaryEnergy k ρ ρ = 0 := by
  unfold boundaryEnergy
  simp

theorem boundary_energy_is_compress_energy (k ρ_in ρ_out : ℝ) :
    boundaryEnergy k ρ_in ρ_out = compressEnergy k ρ_in ρ_out := by
  unfold boundaryEnergy compressEnergy densityStrain
  rfl

def helixCirculation (vx vy : ℝ) : ℝ := vx * vy

def hasHelicalBoundary (vx vy : ℝ) : Prop := vx ≠ 0 ∧ vy ≠ 0

theorem helical_boundary_iff_circulation_nonzero (vx vy : ℝ) :
    hasHelicalBoundary vx vy ↔ helixCirculation vx vy ≠ 0 := by
  unfold hasHelicalBoundary helixCirculation
  exact mul_ne_zero_iff.symm

theorem unidirectional_not_helical (vx : ℝ) :
    ¬ hasHelicalBoundary vx 0 := by
  intro h
  exact h.2 rfl

def foldedDensity (ρ₀ : ℝ) (N : ℕ) : ℝ := (N : ℝ) * ρ₀

theorem folded_density_additive (ρ₀ : ℝ) (N₁ N₂ : ℕ) :
    foldedDensity ρ₀ N₁ + foldedDensity ρ₀ N₂ = foldedDensity ρ₀ (N₁ + N₂) := by
  unfold foldedDensity
  rw [Nat.cast_add, add_mul]

theorem folded_density_mono (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) {N₁ N₂ : ℕ} (hN : N₁ < N₂) :
    foldedDensity ρ₀ N₁ < foldedDensity ρ₀ N₂ := by
  unfold foldedDensity
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hN) hρ₀

theorem more_folds_more_space (ρ₀ c : ℝ) (hρ₀ : 0 < ρ₀) {N₁ N₂ : ℕ} (hN : N₁ < N₂)
    (hc : c ≠ 0) :
    |Matrix.det (densityMetric (foldedDensity ρ₀ N₂) 0 c)| >
    |Matrix.det (densityMetric (foldedDensity ρ₀ N₁) 0 c)| := by
  exact interior_domain_larger (foldedDensity ρ₀ N₂) (foldedDensity ρ₀ N₁) c
    (mul_nonneg (Nat.cast_nonneg N₁) (le_of_lt hρ₀)) (folded_density_mono ρ₀ hρ₀ hN) hc

def domainPotentialFromDensity (α ρ_in ρ_out : ℝ) : ℝ :=
  α * (ρ_in*ρ_in - ρ_out*ρ_out) / 2

theorem potential_difference_coupling_eq (α ρ_in ρ_out : ℝ) :
    domainPotentialFromDensity α ρ_in ρ_out = α * (ρ_in^2 - ρ_out^2) / 2 := by
  unfold domainPotentialFromDensity
  ring

theorem potential_mono_density (α ρ_in₁ ρ_in₂ ρ_out : ℝ) (hα : 0 < α) (hρ₁ : 0 ≤ ρ_in₁)
    (h₁ : ρ_in₁ < ρ_in₂) :
    domainPotentialFromDensity α ρ_in₁ ρ_out < domainPotentialFromDensity α ρ_in₂ ρ_out := by
  unfold domainPotentialFromDensity
  have hs : ρ_in₁*ρ_in₁ < ρ_in₂*ρ_in₂ := by
    nlinarith [hρ₁, h₁]
  have hsub : ρ_in₁*ρ_in₁ - ρ_out*ρ_out < ρ_in₂*ρ_in₂ - ρ_out*ρ_out := by
    linarith
  have hm : α * (ρ_in₁*ρ_in₁ - ρ_out*ρ_out) < α * (ρ_in₂*ρ_in₂ - ρ_out*ρ_out) := by
    exact (mul_lt_mul_iff_of_pos_left hα).mpr hsub
  linarith

theorem larger_potential_larger_space (α c : ℝ) (hα : 0 < α) (hc : c ≠ 0)
    (ρ_in₁ ρ_in₂ ρ_out : ℝ) (hρ₁ : 0 ≤ ρ_in₁) (hρ₂ : 0 ≤ ρ_in₂)
    (hΔ : domainPotentialFromDensity α ρ_in₁ ρ_out < domainPotentialFromDensity α ρ_in₂ ρ_out) :
    |Matrix.det (densityMetric ρ_in₂ 0 c)| >
    |Matrix.det (densityMetric ρ_in₁ 0 c)| := by
  have hlt : ρ_in₁ < ρ_in₂ := by
    unfold domainPotentialFromDensity at hΔ
    have hsq : ρ_in₁*ρ_in₁ < ρ_in₂*ρ_in₂ := by
      have hΔ' : α * (ρ_in₁*ρ_in₁ - ρ_out*ρ_out) < α * (ρ_in₂*ρ_in₂ - ρ_out*ρ_out) := by

        nlinarith

      nlinarith
    have habs : |ρ_in₁| < |ρ_in₂| := by
      have hsq' : ρ_in₁^2 < ρ_in₂^2 := by simpa [sq] using hsq
      exact sq_lt_sq.mp hsq'
    rwa [abs_of_nonneg hρ₁, abs_of_nonneg hρ₂] at habs
  exact interior_domain_larger ρ_in₂ ρ_in₁ c hρ₁ hlt hc

def totalBoundaryPotential (ΔΦ S : ℝ) : ℝ := ΔΦ * S

theorem total_potential_mono (S : ℝ) (hS : 0 < S) (ΔΦ₁ ΔΦ₂ : ℝ) (hΔ : ΔΦ₁ < ΔΦ₂) :
    totalBoundaryPotential ΔΦ₁ S < totalBoundaryPotential ΔΦ₂ S := by
  unfold totalBoundaryPotential
  exact mul_lt_mul_of_pos_right hΔ hS

theorem larger_total_potential_larger_space (α c S : ℝ) (hα : 0 < α) (hS : 0 < S)
    (hc : c ≠ 0) (ρ_in₁ ρ_in₂ ρ_out : ℝ) (hρ₁ : 0 ≤ ρ_in₁) (hρ₂ : 0 ≤ ρ_in₂)
    (hΔ : totalBoundaryPotential (domainPotentialFromDensity α ρ_in₁ ρ_out) S <
          totalBoundaryPotential (domainPotentialFromDensity α ρ_in₂ ρ_out) S) :
    |Matrix.det (densityMetric ρ_in₂ 0 c)| >
    |Matrix.det (densityMetric ρ_in₁ 0 c)| := by
  have hΔ' : domainPotentialFromDensity α ρ_in₁ ρ_out <
      domainPotentialFromDensity α ρ_in₂ ρ_out := by
    unfold totalBoundaryPotential at hΔ
    exact (mul_lt_mul_iff_of_pos_right hS).mp hΔ
  exact larger_potential_larger_space α c hα hc ρ_in₁ ρ_in₂ ρ_out hρ₁ hρ₂ hΔ'

theorem more_folds_larger_potential (α ρ₀ ρ_out : ℝ) (hα : 0 < α) (hρ₀ : 0 < ρ₀)
    {N₁ N₂ : ℕ} (hN : N₁ < N₂) :
    domainPotentialFromDensity α (foldedDensity ρ₀ N₁) ρ_out <
    domainPotentialFromDensity α (foldedDensity ρ₀ N₂) ρ_out := by
  exact potential_mono_density α (foldedDensity ρ₀ N₁) (foldedDensity ρ₀ N₂) ρ_out hα
    (mul_nonneg (Nat.cast_nonneg N₁) (le_of_lt hρ₀)) (folded_density_mono ρ₀ hρ₀ hN)

def selfSustainLimit (ν B κ g2 V : ℝ) : ℝ := B * Real.sqrt (ν * V / (κ * g2))

theorem self_sustain_limit_mono_in_B (ν B₁ B₂ κ g2 V : ℝ)
    (hν : 0 < ν) (hκ : 0 < κ) (hg2 : 0 < g2) (hV : 0 < V)
    (hBlt : B₁ < B₂) :
    selfSustainLimit ν B₁ κ g2 V < selfSustainLimit ν B₂ κ g2 V := by
  unfold selfSustainLimit
  have hx : 0 < ν * V / (κ * g2) := by positivity
  have hk : 0 < Real.sqrt (ν * V / (κ * g2)) := Real.sqrt_pos.mpr hx
  nlinarith [hBlt, hk]

theorem self_sustain_limit_sq (ν B κ g2 V : ℝ)
    (hν : 0 ≤ ν) (hκ : 0 < κ) (hg2 : 0 < g2) (hV : 0 ≤ V) :
    selfSustainLimit ν B κ g2 V ^ 2 = ν * B^2 * V / (κ * g2) := by
  unfold selfSustainLimit
  rw [mul_pow]
  rw [Real.sq_sqrt]
  · ring
  · have hx : 0 ≤ ν * V / (κ * g2) := by positivity
    exact hx

def FOLD_DERIVATION_SCOPE : String :=
  "代数骨架: 密度度规 + 延拓性 + 势差 + 压缩能量 + 边界维持能量 + 螺旋边界 + 褶皱数延拓 + 势差-密度耦合 + 自维持上限; ρ 动力学方程与能量常数数值来源开放"

end SpaceFold
end
