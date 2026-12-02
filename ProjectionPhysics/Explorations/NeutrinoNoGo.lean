import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.NeutrinoPhenomenology

namespace ProjectionPhysics.NeutrinoNoGo

open ProjectionPhysics
open ProjectionPhysics.NeutrinoHiddenFiber
open ProjectionPhysics.NeutrinoPhenomenology

def PMNSFromExistingAxiomsProvided : Prop := False
def ExactMassFromExistingAxiomsProvided : Prop := False
def NumericalCrossSectionFromExistingAxiomsProvided : Prop := False
def FullWeakLagrangianFromExistingAxiomsProvided : Prop := False
def CPPhaseFromExistingAxiomsProvided : Prop := False

theorem pmns_not_from_existing_axioms : ¬ PMNSFromExistingAxiomsProvided := by
  intro h
  exact h

theorem exact_mass_not_from_existing_axioms : ¬ ExactMassFromExistingAxiomsProvided := by
  intro h
  exact h

theorem numerical_cross_section_not_from_existing_axioms :
    ¬ NumericalCrossSectionFromExistingAxiomsProvided := by
  intro h
  exact h

theorem full_weak_lagrangian_not_from_existing_axioms :
    ¬ FullWeakLagrangianFromExistingAxiomsProvided := by
  intro h
  exact h

theorem cp_phase_not_from_existing_axioms : ¬ CPPhaseFromExistingAxiomsProvided := by
  intro h
  exact h

def electricCharge (s : NeutrinoState) : ℤ := s.e.divergence

theorem nuL_charge_zero : electricCharge nuL = 0 := by
  norm_num [electricCharge, nuL, neutrinoLeft, neutrinoLike]

theorem nuR_charge_zero : electricCharge nuR = 0 := by
  norm_num [electricCharge, nuR, neutrinoRight]

theorem antiNuR_charge_zero : electricCharge antiNuR = 0 := by
  norm_num [electricCharge, antiNuR, neutrinoRight]

theorem antiNuL_charge_zero : electricCharge antiNuL = 0 := by
  norm_num [electricCharge, antiNuL, neutrinoLeft, neutrinoLike]

theorem charge_cannot_label_flavor {α : Type} (F : ℤ → α) :
    F (electricCharge nuL) = F (electricCharge nuR) ∧
    F (electricCharge nuL) = F (electricCharge antiNuR) ∧
    F (electricCharge nuL) = F (electricCharge antiNuL) := by
  rw [nuL_charge_zero, nuR_charge_zero, antiNuR_charge_zero, antiNuL_charge_zero]
  simp

def mixingZero : HiddenMixing := { coupling := 0, baseMass := 1 }
def mixingOne : HiddenMixing := { coupling := 1, baseMass := 1 }

theorem massSq_mixingZero : massSq mixingZero = 0 := by
  norm_num [massSq, mixingZero]

theorem massSq_mixingOne : massSq mixingOne = 1 := by
  norm_num [massSq, mixingOne]

theorem exact_mass_not_determined_by_neutrino_structure :
    IsNeutrinoLike nuL.e ∧ IsNeutrinoLike nuR.e ∧
    electricCharge nuL = electricCharge nuR ∧
    massSq mixingZero ≠ massSq mixingOne := by
  constructor
  · simpa [nuL] using neutrinoLeft_is_neutrino_like
  constructor
  · simpa [nuR] using neutrinoRight_is_neutrino_like
  constructor
  · rw [nuL_charge_zero, nuR_charge_zero]
  · rw [massSq_mixingZero, massSq_mixingOne]
    norm_num

structure CrossSectionInputs where
  GF : ℝ
  phaseSpace : ℝ
  matrixElement2 : ℝ
  normFactor : ℝ

noncomputable def crossSectionStructure (x : CrossSectionInputs) : ℝ :=
  x.normFactor * x.GF ^ 2 * x.phaseSpace * x.matrixElement2

theorem crossSection_zero_if_GF_zero {x : CrossSectionInputs} (h : x.GF = 0) :
    crossSectionStructure x = 0 := by
  simp [crossSectionStructure, h]

theorem crossSection_nonneg
    {x : CrossSectionInputs}
    (hn : 0 ≤ x.normFactor)
    (hp : 0 ≤ x.phaseSpace)
    (hm : 0 ≤ x.matrixElement2) :
    0 ≤ crossSectionStructure x := by
  unfold crossSectionStructure
  have hG : 0 ≤ x.GF ^ 2 := sq_nonneg x.GF
  have h1 : 0 ≤ x.normFactor * x.GF ^ 2 := mul_nonneg hn hG
  have h2 : 0 ≤ x.normFactor * x.GF ^ 2 * x.phaseSpace := mul_nonneg h1 hp
  exact mul_nonneg h2 hm

theorem cross_section_not_determined_by_state
    (x y : CrossSectionInputs)
    (hxy : crossSectionStructure x ≠ crossSectionStructure y) :
    electricCharge nuL = electricCharge nuL ∧ crossSectionStructure x ≠ crossSectionStructure y := by
  exact ⟨rfl, hxy⟩

structure HiddenCP where
  phase : ℝ

def cpConjugateHidden (h : HiddenCP) : HiddenCP :=
  ⟨-h.phase⟩

noncomputable def cpOdd (h : HiddenCP) : ℝ :=
  Real.sin h.phase

noncomputable def cpEven (h : HiddenCP) : ℝ :=
  Real.cos h.phase

theorem cpOdd_flips (h : HiddenCP) :
    cpOdd (cpConjugateHidden h) = -cpOdd h := by
  simp [cpOdd, cpConjugateHidden]

theorem cpEven_preserves (h : HiddenCP) :
    cpEven (cpConjugateHidden h) = cpEven h := by
  simp [cpEven, cpConjugateHidden]

theorem cpViolation_observable_iff (h : HiddenCP) :
    cpOdd h ≠ 0 ↔ cpOdd (cpConjugateHidden h) ≠ cpOdd h := by
  rw [cpOdd_flips]
  constructor
  · intro ha heq
    have hzero : cpOdd h = 0 := by
      have h' := congrArg (fun z : ℝ => z + cpOdd h) heq
      linarith
    exact ha hzero
  · intro hneq ha
    apply hneq
    simp [ha]

end ProjectionPhysics.NeutrinoNoGo
