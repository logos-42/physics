import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.FlavourMassBasis
import ProjectionPhysics.Explorations.NeutrinoNoGo

namespace ProjectionPhysics.NeutrinoBridge

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.FlavourMassBasis
open ProjectionPhysics.NeutrinoNoGo

abbrev Vec3 := Fin 3 → ℂ

def inner3 (u v : Vec3) : ℂ :=
  u 0 * star (v 0) + u 1 * star (v 1) + u 2 * star (v 2)

structure FlavourMassBridge where
  flavor : Fin 3 → Vec3
  mass : Fin 3 → Vec3
  U : PMNSMatrix
  overlap_eq : ∀ a i : Fin 3, U a i = inner3 (flavor a) (mass i)
  unitarity : rowUnitary U

def toPMNSData (B : FlavourMassBridge) : PMNSData :=
  { U := B.U
    unitarity := B.unitarity }

theorem toPMNSData_overlap (B : FlavourMassBridge) (a i : Fin 3) :
    (toPMNSData B).U a i = inner3 (B.flavor a) (B.mass i) := by
  exact B.overlap_eq a i

def massOfFlowState (M0 : ℝ) (s : FlowState) : ℝ :=
  M0 * massFactor s

theorem massOfFlowState_nonneg {M0 : ℝ} {s : FlowState}
    (hM0 : 0 ≤ M0) (hmu : s.mu ≤ 1) :
    0 ≤ massOfFlowState M0 s := by
  unfold massOfFlowState massFactor
  exact mul_nonneg hM0 (sub_nonneg.mpr hmu)

theorem massOfFlowState_reverse (M0 : ℝ) (s : FlowState) :
    massOfFlowState M0 (reverseFlow s) = massOfFlowState M0 s := by
  simp [massOfFlowState, massFactor, reverseFlow]

noncomputable def overlapMatrixElement2 (U : PMNSMatrix) (a i : Fin 3) : ℝ :=
  Complex.normSq (U a i)

theorem overlapMatrixElement2_nonneg (U : PMNSMatrix) (a i : Fin 3) :
    0 ≤ overlapMatrixElement2 U a i := by
  exact Complex.normSq_nonneg (U a i)

noncomputable def structuralCrossSectionFromPMNS
    (x : CrossSectionInputs) (U : PMNSMatrix) (a i : Fin 3) : ℝ :=
  x.normFactor * x.GF ^ 2 * x.phaseSpace * overlapMatrixElement2 U a i

theorem structuralCrossSectionFromPMNS_zero_GF
    (x : CrossSectionInputs) (U : PMNSMatrix) (a i : Fin 3) (h : x.GF = 0) :
    structuralCrossSectionFromPMNS x U a i = 0 := by
  simp [structuralCrossSectionFromPMNS, h]

theorem structuralCrossSectionFromPMNS_nonneg
    {x : CrossSectionInputs} (U : PMNSMatrix) (a i : Fin 3)
    (hn : 0 ≤ x.normFactor) (hp : 0 ≤ x.phaseSpace) :
    0 ≤ structuralCrossSectionFromPMNS x U a i := by
  unfold structuralCrossSectionFromPMNS
  have hG : 0 ≤ x.GF ^ 2 := sq_nonneg x.GF
  have hM := overlapMatrixElement2_nonneg U a i
  have h1 : 0 ≤ x.normFactor * x.GF ^ 2 := mul_nonneg hn hG
  have h2 : 0 ≤ x.normFactor * x.GF ^ 2 * x.phaseSpace := mul_nonneg h1 hp
  exact mul_nonneg h2 hM

end ProjectionPhysics.NeutrinoBridge
