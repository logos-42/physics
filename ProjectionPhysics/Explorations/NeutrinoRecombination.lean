import Mathlib.Algebra.Group.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.NeutralHiddenOscillation
import ProjectionPhysics.Explorations.FlavourMassBasis
import ProjectionPhysics.Explorations.HiddenGaugeField

namespace ProjectionPhysics.NeutrinoRecombination

open ProjectionPhysics
open ProjectionPhysics.NeutralHiddenOscillation
open ProjectionPhysics.FlavourMassBasis
open ProjectionPhysics.HiddenGaugeField

variable {n : ℕ} [NeZero n]

structure RecombinationPackage (n : ℕ) [NeZero n] where
  circulation : HiddenNeutrino n
  pmns : PMNSData

theorem recombination_neutral (P : RecombinationPackage n) (i : Fin n) :
    divCycle P.circulation.hidden i = 0 :=
  hidden_neutral P.circulation i

theorem recombination_mass_nonneg (P : RecombinationPackage n) :
    0 ≤ hiddenMassSq P.circulation.hidden :=
  hidden_neutrino_mass_nonneg P.circulation

theorem recombination_anti_same_mass (P : RecombinationPackage n) :
    hiddenMassSq (antiHiddenNeutrino P.circulation).hidden =
      hiddenMassSq P.circulation.hidden :=
  anti_hidden_mass_sq P.circulation

theorem recombination_anti_lepton_sign (P : RecombinationPackage n) :
    orientationSign (circulation (antiHiddenNeutrino P.circulation).hidden) =
      -orientationSign (circulation P.circulation.hidden) :=
  anti_hidden_lepton_sign P.circulation

theorem recombination_pmns_cp_flip (P : RecombinationPackage n) (a b i j : Fin 3) :
    jarlskog (starMatrix P.pmns.U) a b i j = -jarlskog P.pmns.U a b i j :=
  jarlskog_star P.pmns.U a b i j

def IsConjugationInvariant {G : Type} [Group G] (w : G) : Prop :=
  ∀ g : G, g⁻¹ * w * g = w

def HasConjugationSignal {G : Type} [Group G] (w : G) : Prop :=
  ∃ g : G, g⁻¹ * w * g ≠ w

theorem hasConjugationSignal_iff {G : Type} [Group G] (w : G) :
    HasConjugationSignal w ↔ ¬ IsConjugationInvariant w := by
  constructor
  · rintro ⟨g, hg⟩ hinv
    exact hg (hinv g)
  · intro hnot
    by_contra hnone
    apply hnot
    intro g
    by_contra hg
    exact hnone ⟨g, hg⟩

theorem recombination_closed_pure_holonomy
    {V : Type} {d : ℕ} (L : Lattice V d) {G : Type} [Group G]
    (gphase : V → G) (v : V) (p : List (Fin d))
    (hclose : endpoint L v p = v) :
    holonomy L (pureConnection L gphase) v p = 1 := by
  rw [pureConnection_holonomy]
  rw [hclose]
  simp

theorem weak_chirality_readout_not_derived :
    ¬ WeakChiralityFromHiddenOrientation :=
  weak_chirality_not_from_hidden_orientation

end ProjectionPhysics.NeutrinoRecombination
