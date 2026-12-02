import ProjectionPhysics.MuFieldCoupling
import ProjectionPhysics.MassCancellation

noncomputable section

namespace ProjectionPhysics.MuAxiomChain

open ProjectionPhysics.GravityControl
open ProjectionPhysics.MuFieldCoupling
open PlasmaDynamics
open MassCancellation

variable {ι : Type} [DecidableEq ι]

theorem mac1_flatten_once_mu_one (A : Finset ι) (hA : A.Nonempty) (v₀ v : ι → ℝ)
    (μ : ℝ) (h0 : fluctuationEnergy A v₀ ≠ 0) :
    muAfterFlatten A v₀ v μ = 1 :=
  muAfterFlatten_eq_one A hA v₀ v μ h0

theorem mac2_mu_one_zero_mass (s : ℝ) : effectiveAnchor s 1 = 0 := by
  unfold effectiveAnchor
  ring

theorem mac3_flatten_chain_comoving (A : Finset ι) (hA : A.Nonempty) (v₀ v : ι → ℝ)
    (μ s : ℝ) (h0 : fluctuationEnergy A v₀ ≠ 0) :
    deviationFromFlow (effectiveAnchor s (muAfterFlatten A v₀ v μ)) = 0 := by
  rw [muAfterFlatten_eq_one A hA v₀ v μ h0]
  have hz : MassCancellation.anchorMassSq (effectiveAnchor s 1) = 0 := by
    unfold MassCancellation.anchorMassSq effectiveAnchor
    ring
  exact amc2_massless_comoving (effectiveAnchor s 1) hz

theorem mac4_reach_window_iff (μ₀ η μT : ℝ) (n : ℕ)
    (hn : (1 - η) ^ n * (1 - μ₀) ≤ 1 - μT) :
    μT ≤ muChain μ₀ η n := by
  rw [muChain_closed_form]
  nlinarith

theorem mac5_window_reached_example :
    (0.9997 : ℝ) ≤ muChain 0.15 0.5 12 := by
  rw [muChain_closed_form]
  norm_num

theorem mac6a_finite_steps_below_one (μ η : ℝ) (hμ : μ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ n : ℕ, muChain μ η n < 1 :=
  muChain_lt_one μ η hμ hη0 hη1

theorem mac6b_freeze_at_window (μT : ℝ) : muChain μT 0 1 = μT := by
  simp [muChain, muStep]

noncomputable def etaControl (μT ηInj μ : ℝ) : ℝ :=
  if μT ≤ μ then 0 else min ηInj ((μT - μ) / (1 - μ))

noncomputable def muControl (μT ηInj μ₀ : ℝ) : ℕ → ℝ
  | 0 => μ₀
  | n + 1 => muStep (muControl μT ηInj μ₀ n) (etaControl μT ηInj (muControl μT ηInj μ₀ n))

theorem mac7_clamped_step_le_target (μT η μ : ℝ) (hμle : μ ≤ μT) (hμ : μ < 1)
    (hη : 0 ≤ η) (h : η ≤ (μT - μ) / (1 - μ)) :
    muStep μ η ≤ μT := by
  unfold muStep
  have hb : 1 - μ ≠ 0 := by linarith
  have hdiff : 0 ≤ 1 - μ := by linarith
  have hdiv : η * (1 - μ) ≤ ((μT - μ) / (1 - μ)) * (1 - μ) :=
    mul_le_mul_of_nonneg_right h hdiff
  have hdiv' : η * (1 - μ) ≤ μT - μ := by
    calc
      η * (1 - μ) ≤ ((μT - μ) / (1 - μ)) * (1 - μ) := hdiv
      _ = μT - μ := by field_simp [hb]
  nlinarith

theorem mac7_control_step_le_target (μT ηInj μ : ℝ) (hμle : μ ≤ μT) (hμ : μ < 1)
    (hη : 0 ≤ ηInj) (hT : μT < 1) :
    muStep μ (etaControl μT ηInj μ) ≤ μT := by
  unfold etaControl
  by_cases hgate : μT ≤ μ
  · rw [if_pos hgate]
    simp [muStep]
    exact hμle
  · rw [if_neg hgate]
    have hlt : μ < μT := by linarith
    have hramp0 : 0 ≤ (μT - μ) / (1 - μ) := by
      exact div_nonneg (by linarith) (by linarith)
    have hmin_le : min ηInj ((μT - μ) / (1 - μ)) ≤ (μT - μ) / (1 - μ) :=
      min_le_right _ _
    have hmin0 : 0 ≤ min ηInj ((μT - μ) / (1 - μ)) := le_min hη hramp0
    exact mac7_clamped_step_le_target μT (min ηInj ((μT - μ) / (1 - μ))) μ hμle hμ hmin0 hmin_le

theorem mac8_control_invariant (μT ηInj μ₀ : ℝ) (hμ0le : μ₀ ≤ μT) (hμ0 : μ₀ < 1)
    (hη : 0 ≤ ηInj) (hT : μT < 1) :
    ∀ n : ℕ, muControl μT ηInj μ₀ n ≤ μT := by
  intro n
  induction n with
  | zero =>
      simp [muControl]
      exact hμ0le
  | succ k ih =>
      change muStep (muControl μT ηInj μ₀ k) (etaControl μT ηInj (muControl μT ηInj μ₀ k)) ≤ μT
      exact mac7_control_step_le_target μT ηInj (muControl μT ηInj μ₀ k) ih
        (lt_of_le_of_lt ih hT) hη hT

theorem mac9_clamp_inactive (μT ηInj μ : ℝ) (hμlt : μ < μT)
    (hη : ηInj ≤ (μT - μ) / (1 - μ)) :
    etaControl μT ηInj μ = ηInj := by
  unfold etaControl
  rw [if_neg (not_le.mpr hμlt), min_eq_left hη]

theorem mac10_control_freeze (μT ηInj μ : ℝ) (hμ : μT ≤ μ) :
    muStep μ (etaControl μT ηInj μ) = μ := by
  unfold etaControl
  rw [if_pos hμ]
  simp [muStep]

end ProjectionPhysics.MuAxiomChain

end
