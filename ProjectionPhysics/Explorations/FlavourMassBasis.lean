import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ProjectionPhysics.FlavourMassBasis

open ProjectionPhysics

abbrev PMNSMatrix := Fin 3 → Fin 3 → ℂ

def starMatrix (U : PMNSMatrix) : PMNSMatrix :=
  fun a i => star (U a i)

def rowInner (U : PMNSMatrix) (a b : Fin 3) : ℂ :=
  U a 0 * star (U b 0) + U a 1 * star (U b 1) + U a 2 * star (U b 2)

def rowUnitary (U : PMNSMatrix) : Prop :=
  ∀ a b : Fin 3, rowInner U a b = if a = b then 1 else 0

structure PMNSData where
  U : PMNSMatrix
  unitarity : rowUnitary U

theorem rowInner_self (U : PMNSData) (a : Fin 3) :
    rowInner U.U a a = 1 := by
  simpa using U.unitarity a a

theorem rowInner_offdiag (U : PMNSData) {a b : Fin 3} (h : a ≠ b) :
    rowInner U.U a b = 0 := by
  simpa [h] using U.unitarity a b

noncomputable def jarlskog (U : PMNSMatrix) (a b i j : Fin 3) : ℝ :=
  (U a i * U b j * star (U a j) * star (U b i)).im

theorem jarlskog_star (U : PMNSMatrix) (a b i j : Fin 3) :
    jarlskog (starMatrix U) a b i j = -jarlskog U a b i j := by
  simp [jarlskog, starMatrix]
  ring

def IsRealPMNS (U : PMNSMatrix) : Prop :=
  ∀ a i : Fin 3, (U a i).im = 0

theorem jarlskog_eq_zero_of_real {U : PMNSMatrix} (hU : IsRealPMNS U)
    (a b i j : Fin 3) : jarlskog U a b i j = 0 := by
  unfold jarlskog
  have h1 : (U a i).im = 0 := hU a i
  have h2 : (U b j).im = 0 := hU b j
  have h3 : (U a j).im = 0 := hU a j
  have h4 : (U b i).im = 0 := hU b i
  simp [h1, h2, h3, h4]

end ProjectionPhysics.FlavourMassBasis
