import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenGaugeField
import ProjectionPhysics.Explorations.HiddenSourcePMNS
import ProjectionPhysics.Explorations.HolonomyPlaquette

namespace ProjectionPhysics.HiddenBundleDefect

open ProjectionPhysics
open ProjectionPhysics.FlavourMassBasis
open ProjectionPhysics.HiddenGaugeField
open ProjectionPhysics.HiddenSourcePMNS

abbrev EdgePhase := Phase

def cyclicSquare : Lattice (Fin 4) 1 where
  step v _ := v + 1
  commute v i j := by
    fin_cases i
    fin_cases j
    rfl

def squarePath : List (Fin 1) := [0, 0, 0, 0]

def plaquetteHolonomy (e : Fin 4 → EdgePhase) : EdgePhase :=
  e 0 * e 1 * e 2 * e 3

lemma holonomy_eq_plaquetteHolonomy (e : Fin 4 → EdgePhase) :
    holonomy cyclicSquare (fun v _ => e v) 0 squarePath = plaquetteHolonomy e := by
  simp [squarePath, cyclicSquare, holonomy, plaquetteHolonomy, mul_assoc]

lemma squareEndpoint : endpoint cyclicSquare 0 squarePath = 0 := by
  simp [squarePath, cyclicSquare, endpoint]

def pureGaugeEdges (g : Fin 4 → EdgePhase) : Fin 4 → EdgePhase :=
  fun i => (g i)⁻¹ * g (i + 1)

lemma pureGaugeEdges_eq_pureConnection (g : Fin 4 → EdgePhase) :
    (fun v (_ : Fin 1) => pureGaugeEdges g v) = pureConnection cyclicSquare g := by
  funext v i
  fin_cases i
  rfl

theorem plaquetteHolonomy_pureGauge_one (g : Fin 4 → EdgePhase) :
    plaquetteHolonomy (pureGaugeEdges g) = 1 := by
  rw [← holonomy_eq_plaquetteHolonomy]
  rw [pureGaugeEdges_eq_pureConnection]
  rw [HiddenGaugeField.pureConnection_holonomy (L := cyclicSquare) g 0 squarePath]
  rw [squareEndpoint]
  simp

def oneDefectEdges (d : EdgePhase) : Fin 4 → EdgePhase :=
  fun i => if i = 3 then d else 1

theorem plaquetteHolonomy_oneDefect (d : EdgePhase) :
    plaquetteHolonomy (oneDefectEdges d) = d := by
  simp [plaquetteHolonomy, oneDefectEdges]

def IsPureGaugeEdgePhase (e : Fin 4 → EdgePhase) : Prop :=
  ∃ g : Fin 4 → EdgePhase, e = pureGaugeEdges g

theorem not_isPureGaugeEdgePhase_of_plaquetteHolonomy_ne_one
    {e : Fin 4 → EdgePhase} (h : plaquetteHolonomy e ≠ 1) :
    ¬ IsPureGaugeEdgePhase e := by
  rintro ⟨g, hg⟩
  exact h (by
    rw [hg]
    exact plaquetteHolonomy_pureGauge_one g)

theorem oneDefectEdges_not_isPureGaugeEdgePhase {d : EdgePhase} (hd : d ≠ 1) :
    ¬ IsPureGaugeEdgePhase (oneDefectEdges d) := by
  apply not_isPureGaugeEdgePhase_of_plaquetteHolonomy_ne_one
  rw [plaquetteHolonomy_oneDefect]
  exact hd

theorem cp_nonzero_requires_plaquetteHolonomy_ne_one
    (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) (hU : IsRealPMNS U)
    (a b i j : Fin 3)
    (hJ : jarlskog (phasePMNS θ U) a b i j ≠ 0) :
    HolonomyPlaquette.plaquetteHolonomy θ a b i j ≠ 1 := by
  intro hplaq
  have hdef : HolonomyPlaquette.plaquetteDefect θ a b i j = 0 := by
    unfold HolonomyPlaquette.plaquetteDefect
    rw [hplaq]
    ring
  exact hJ (HolonomyPlaquette.jarlskog_eq_zero_of_plaquetteDefect_zero θ U hU a b i j hdef)

theorem cp_nonzero_requires_nonFactorizablePhase
    (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) (hU : IsRealPMNS U)
    (a b i j : Fin 3)
    (hJ : jarlskog (phasePMNS θ U) a b i j ≠ 0) :
    ¬ FactorizablePhase θ := by
  exact HiddenSourcePMNS.cp_nonzero_requires_nonfactorizable θ U hU a b i j hJ

end ProjectionPhysics.HiddenBundleDefect
