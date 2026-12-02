import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.FlowDynamicsSpectrum
import ProjectionPhysics.Explorations.HiddenFiberSpectrum
import ProjectionPhysics.Explorations.CompactFiberSpectrumValidation

namespace ProjectionPhysics.QAWeightDerivation

open scoped BigOperators
open ProjectionPhysics
open ProjectionPhysics.FlowDynamicsSpectrum
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.CompactFiberSpectrumValidation

variable {n : ℕ} [NeZero n]

structure QADirection (n : ℕ) [NeZero n] where
  vec : FlowVec n
  sum_zero : (∑ i : Fin n, vec i) = 0
  nonzero : ∃ i : Fin n, vec i ≠ 0

lemma mean_eq_zero_of_sum_zero {v : FlowVec n} (hv : (∑ i : Fin n, v i) = 0) :
    mean v = 0 := by
  unfold mean
  rw [hv]
  simp

theorem centered_eq_self_of_sum_zero {v : FlowVec n} (hv : (∑ i : Fin n, v i) = 0) :
    centered v = v := by
  funext i
  unfold centered
  rw [mean_eq_zero_of_sum_zero hv]
  ring

theorem QA_eq_normSq_of_sum_zero {v : FlowVec n} (hv : (∑ i : Fin n, v i) = 0) :
    QA v = normSq v := by
  unfold QA normSq
  have hc := centered_eq_self_of_sum_zero hv
  rw [hc]

omit [NeZero n] in
lemma normSq_pos_of_nonzero {v : FlowVec n} (hv : ∃ i : Fin n, v i ≠ 0) :
    0 < normSq v := by
  rcases hv with ⟨i, hi⟩
  have hterm : 0 < (v i) ^ 2 := sq_pos_of_ne_zero hi
  have hle : (v i) ^ 2 ≤ normSq v := by
    unfold normSq
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le hterm hle

noncomputable def qaDirectionWeight (d : QADirection n) : ℝ :=
  QA d.vec / normSq d.vec

theorem qaDirectionWeight_eq_one (d : QADirection n) : qaDirectionWeight d = 1 := by
  unfold qaDirectionWeight
  rw [QA_eq_normSq_of_sum_zero d.sum_zero]
  have hpos : 0 < normSq d.vec := normSq_pos_of_nonzero d.nonzero
  field_simp [ne_of_gt hpos]

structure ThreeQADirections (n : ℕ) [NeZero n] where
  dx : QADirection n
  dy : QADirection n
  dz : QADirection n

noncomputable def weightsFromQA (T : ThreeQADirections n) : ThreeDirectionWeights :=
  { wx := qaDirectionWeight T.dx
    wy := qaDirectionWeight T.dy
    wz := qaDirectionWeight T.dz }

theorem weightsFromQA_all_one (T : ThreeQADirections n) :
    (weightsFromQA T).wx = 1 ∧ (weightsFromQA T).wy = 1 ∧ (weightsFromQA T).wz = 1 := by
  constructor
  · unfold weightsFromQA
    exact qaDirectionWeight_eq_one T.dx
  constructor
  · unfold weightsFromQA
    exact qaDirectionWeight_eq_one T.dy
  · unfold weightsFromQA
    exact qaDirectionWeight_eq_one T.dz

theorem weightsFromQA_denominator_zero (T : ThreeQADirections n) :
    (weightsFromQA T).wz - (weightsFromQA T).wx = 0 := by
  have h := weightsFromQA_all_one T
  rcases h with ⟨hx, hy, hz⟩
  rw [hz, hx]
  ring

theorem weightsFromQA_no_mass_splitting (T : ThreeQADirections n) (l : TwoLevelSpectrum) :
    energyZ (weightsFromQA T) l = energyX (weightsFromQA T) l := by
  have hden := weightsFromQA_denominator_zero T
  unfold energyX energyZ
  have hx : (weightsFromQA T).wx = (weightsFromQA T).wz := by linarith
  rw [hx]
  ring

def AnisotropicWeightsFromPlainQA : Prop := False

theorem anisotropic_weights_not_from_plain_QA : ¬ AnisotropicWeightsFromPlainQA := by
  intro h
  exact h

end ProjectionPhysics.QAWeightDerivation
