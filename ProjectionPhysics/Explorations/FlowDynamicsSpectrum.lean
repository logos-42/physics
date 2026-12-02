import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ProjectionPhysics.FlowDynamicsSpectrum

open scoped BigOperators

abbrev FlowVec (n : ℕ) := Fin n → ℝ

noncomputable def mean [NeZero n] (u : FlowVec n) : ℝ :=
  (∑ i : Fin n, u i) / (n : ℝ)

noncomputable def centered [NeZero n] (u : FlowVec n) (i : Fin n) : ℝ :=
  u i - mean u

noncomputable def QA [NeZero n] (u : FlowVec n) : ℝ :=
  ∑ i : Fin n, (centered u i) ^ 2

noncomputable def flattenStep [NeZero n] (u : FlowVec n) (η : ℝ) : FlowVec n :=
  fun i => mean u + (1 - η) * centered u i

lemma natCast_ne_zero [NeZero n] : (n : ℝ) ≠ 0 := by
  exact_mod_cast (NeZero.ne n)

theorem sum_centered_zero [NeZero n] (u : FlowVec n) :
    (∑ i : Fin n, centered u i) = 0 := by
  unfold centered mean
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_const]
  field_simp [natCast_ne_zero (n := n)]
  ring

theorem mean_flatten [NeZero n] (u : FlowVec n) (η : ℝ) :
    mean (flattenStep u η) = mean u := by
  unfold mean
  have hsum : (∑ i : Fin n, flattenStep u η i) = ∑ i : Fin n, u i := by
    unfold flattenStep centered
    rw [Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    have hc : (∑ i : Fin n, (u i - mean u)) = 0 := by
      exact sum_centered_zero u
    rw [hc]
    simp [mean, Finset.sum_const]
    field_simp [natCast_ne_zero (n := n)]
  rw [hsum]

theorem centered_flatten [NeZero n] (u : FlowVec n) (η i) :
    centered (flattenStep u η) i = (1 - η) * centered u i := by
  change (flattenStep u η i - mean (flattenStep u η)) = (1 - η) * (u i - mean u)
  rw [mean_flatten]
  unfold flattenStep
  unfold centered
  ring_nf

theorem QA_flatten [NeZero n] (u : FlowVec n) (η : ℝ) :
    QA (flattenStep u η) = (1 - η) ^ 2 * QA u := by
  unfold QA
  calc
    (∑ i : Fin n, (centered (flattenStep u η) i) ^ 2)
        = ∑ i : Fin n, ((1 - η) ^ 2 * (centered u i) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [centered_flatten]
            ring
    _ = (1 - η) ^ 2 * ∑ i : Fin n, (centered u i) ^ 2 := by
            rw [Finset.mul_sum]

theorem QA_nonneg [NeZero n] (u : FlowVec n) : 0 ≤ QA u := by
  unfold QA
  exact Finset.sum_nonneg (fun i hi => sq_nonneg (centered u i))

theorem QA_decreases [NeZero n] (u : FlowVec n) {η : ℝ}
    (h0 : 0 ≤ η) (h2 : η ≤ 2) :
    QA (flattenStep u η) ≤ QA u := by
  rw [QA_flatten]
  have hsq : (1 - η) ^ 2 ≤ 1 := by
    nlinarith [h0, h2]
  have hQ : 0 ≤ QA u := QA_nonneg u
  nlinarith

def muStep (μ η : ℝ) : ℝ := μ + η * (1 - μ)

def iterateMu (μ η : ℝ) : ℕ → ℝ
  | 0 => μ
  | k + 1 => muStep (iterateMu μ η k) η

theorem muStep_zero (μ : ℝ) : muStep μ 0 = μ := by
  simp [muStep]

theorem muStep_one (μ : ℝ) : muStep μ 1 = 1 := by
  simp [muStep]

theorem one_sub_muStep (μ η : ℝ) :
    1 - muStep μ η = (1 - η) * (1 - μ) := by
  unfold muStep
  ring

theorem one_sub_iterateMu (μ η : ℝ) :
    ∀ n : ℕ, 1 - iterateMu μ η n = (1 - η) ^ n * (1 - μ) := by
  intro n
  induction n with
  | zero => simp [iterateMu]
  | succ k ih =>
      simp [iterateMu, one_sub_muStep, ih]
      ring

end ProjectionPhysics.FlowDynamicsSpectrum
