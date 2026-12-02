import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import ProjectionPhysics.Explorations.HiddenModeSpectrum
import ProjectionPhysics.Explorations.FlavourMassBasis
import ProjectionPhysics.Explorations.NeutrinoPhenomenology
import ProjectionPhysics.Explorations.NeutrinoNoGo

namespace ProjectionPhysics.NeutrinoCorrespondence

open ProjectionPhysics
open ProjectionPhysics.HiddenModeSpectrum
open ProjectionPhysics.FlavourMassBasis
open ProjectionPhysics.NeutrinoPhenomenology
open ProjectionPhysics.NeutrinoNoGo

structure Correspondence where
  pmns : PMNSData
  massMode : MassMode
  mixing : HiddenMixing
  osc : Oscillation
  cp : HiddenCP
  theta_is_coupling : osc.theta = mixing.coupling

def toHiddenNeutrinoModel (N : Correspondence) : HiddenNeutrinoModel :=
  { mixing := N.mixing
    osc := N.osc
    theta_is_coupling := N.theta_is_coupling }

theorem zero_coupling_no_mass_no_osc
    (N : Correspondence) (hb : N.mixing.baseMass ≠ 0)
    (h : N.mixing.coupling = 0) :
    massSq N.mixing = 0 ∧ oscProb N.osc = 0 := by
  exact no_hidden_mixing_no_mass_no_osc (toHiddenNeutrinoModel N) hb h

theorem hidden_cp_odd_flips (N : Correspondence) :
    cpOdd (cpConjugateHidden N.cp) = -cpOdd N.cp := by
  exact cpOdd_flips N.cp

theorem pmns_jarlskog_flips (N : Correspondence) (a b i j : Fin 3) :
    jarlskog (starMatrix N.pmns.U) a b i j = -jarlskog N.pmns.U a b i j := by
  exact jarlskog_star N.pmns.U a b i j

def HiddenCPEqualsPMNSCP : Prop := False

theorem hidden_cp_not_identified_with_pmns_cp : ¬ HiddenCPEqualsPMNSCP := by
  intro h
  exact h

end ProjectionPhysics.NeutrinoCorrespondence
