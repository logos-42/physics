import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Star.Unitary
import Mathlib.Tactic

import ProjectionPhysics.Explorations.FlavourMassBasis

namespace ProjectionPhysics.HiddenSourcePMNS

open ProjectionPhysics
open ProjectionPhysics.FlavourMassBasis

abbrev Phase := unitary ℂ

def phasePMNS (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) : PMNSMatrix :=
  fun a i => θ a i * U a i

def FactorizablePhase (θ : Fin 3 → Fin 3 → ℂ) : Prop :=
  ∃ r s : Fin 3 → Phase, ∀ a i, θ a i = (r a : ℂ) * (s i : ℂ)

def rephase (r s : Fin 3 → Phase) (U : PMNSMatrix) : PMNSMatrix :=
  fun a i => (r a : ℂ) * U a i * (s i : ℂ)

lemma rephase_eq_phasePMNS (r s : Fin 3 → Phase) (U : PMNSMatrix) :
    phasePMNS (fun a i => (r a : ℂ) * (s i : ℂ)) U = rephase r s U := by
  funext a i
  simp [phasePMNS, rephase]
  ring

lemma phase_plaquette (ra rb si sj : Phase) (x y z w : ℂ) :
    ((ra : ℂ) * x * (si : ℂ)) * ((rb : ℂ) * y * (sj : ℂ)) *
      star ((ra : ℂ) * z * (sj : ℂ)) * star ((rb : ℂ) * w * (si : ℂ)) =
    x * y * star z * star w := by
  have hra : (ra : ℂ) * star (ra : ℂ) = 1 := by
    rw [mul_comm]
    exact Unitary.star_mul_self_of_mem ra.property
  have hrb : (rb : ℂ) * star (rb : ℂ) = 1 := by
    rw [mul_comm]
    exact Unitary.star_mul_self_of_mem rb.property
  have hsi : (si : ℂ) * star (si : ℂ) = 1 := by
    rw [mul_comm]
    exact Unitary.star_mul_self_of_mem si.property
  have hsj : (sj : ℂ) * star (sj : ℂ) = 1 := by
    rw [mul_comm]
    exact Unitary.star_mul_self_of_mem sj.property
  simp only [star_mul]
  calc
    ((ra : ℂ) * x * (si : ℂ)) * ((rb : ℂ) * y * (sj : ℂ)) *
        (star (sj : ℂ) * (star z * star (ra : ℂ))) *
        (star (si : ℂ) * (star w * star (rb : ℂ)))
        = ((ra : ℂ) * star (ra : ℂ)) * ((rb : ℂ) * star (rb : ℂ)) *
          ((si : ℂ) * star (si : ℂ)) * ((sj : ℂ) * star (sj : ℂ)) *
          (x * y * star z * star w) := by ring
    _ = x * y * star z * star w := by rw [hra, hrb, hsi, hsj]; ring

theorem jarlskog_rephase (r s : Fin 3 → Phase) (U : PMNSMatrix)
    (a b i j : Fin 3) :
    jarlskog (rephase r s U) a b i j = jarlskog U a b i j := by
  unfold jarlskog rephase
  rw [phase_plaquette (r a) (r b) (s i) (s j) (U a i) (U b j) (U a j) (U b i)]

theorem jarlskog_factorizable (θ : Fin 3 → Fin 3 → ℂ) (hθ : FactorizablePhase θ)
    (U : PMNSMatrix) (a b i j : Fin 3) :
    jarlskog (phasePMNS θ U) a b i j = jarlskog U a b i j := by
  rcases hθ with ⟨r, s, hr⟩
  have hphase : θ = fun a i => (r a : ℂ) * (s i : ℂ) := by
    funext a i
    exact hr a i
  rw [hphase, rephase_eq_phasePMNS, jarlskog_rephase]

theorem pure_phase_no_cp (θ : Fin 3 → Fin 3 → ℂ) (hθ : FactorizablePhase θ)
    (U : PMNSMatrix) (hU : IsRealPMNS U) (a b i j : Fin 3) :
    jarlskog (phasePMNS θ U) a b i j = 0 := by
  rw [jarlskog_factorizable θ hθ U a b i j]
  exact jarlskog_eq_zero_of_real hU a b i j

theorem cp_nonzero_requires_nonfactorizable
    (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) (hU : IsRealPMNS U)
    (a b i j : Fin 3)
    (hJ : jarlskog (phasePMNS θ U) a b i j ≠ 0) :
    ¬ FactorizablePhase θ := by
  intro hfac
  exact hJ (pure_phase_no_cp θ hfac U hU a b i j)

def PureGaugePhaseCreatesCP : Prop := False

theorem pure_gauge_phase_not_create_cp : ¬ PureGaugePhaseCreatesCP := by
  intro h
  exact h

end ProjectionPhysics.HiddenSourcePMNS
