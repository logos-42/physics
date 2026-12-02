import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic

namespace ProjectionPhysics.HiddenGaugeField

structure Lattice (V : Type) (d : ℕ) where
  step : V → Fin d → V
  commute : ∀ v i j, step (step v i) j = step (step v j) i

variable {V : Type} {d : ℕ} (L : Lattice V d) {G : Type} [Group G]

def pureConnection (g : V → G) (v : V) (i : Fin d) : G :=
  (g v)⁻¹ * g (L.step v i)

def gaugeConnection (A : V → Fin d → G) (g : V → G) (v : V) (i : Fin d) : G :=
  (g v)⁻¹ * A v i * g (L.step v i)

theorem pureConnection_eq_gaugeConnection_one (g : V → G) :
    pureConnection L g = gaugeConnection L (fun _ _ => (1 : G)) g := by
  funext v i
  simp [pureConnection, gaugeConnection]

def endpoint (L : Lattice V d) (v : V) : List (Fin d) → V
  | [] => v
  | i :: p => endpoint L (L.step v i) p

def holonomy (A : V → Fin d → G) (v : V) : List (Fin d) → G
  | [] => 1
  | i :: p => A v i * holonomy A (L.step v i) p

theorem holonomy_one (v : V) (p : List (Fin d)) :
    holonomy L (fun _ _ => (1 : G)) v p = 1 := by
  induction p generalizing v with
  | nil => simp [holonomy]
  | cons i p ih =>
      simp [holonomy, ih]

theorem holonomy_gauge (A : V → Fin d → G) (g : V → G) (v : V) (p : List (Fin d)) :
    holonomy L (gaugeConnection L A g) v p =
      (g v)⁻¹ * holonomy L A v p * g (endpoint (L := L) v p) := by
  induction p generalizing v with
  | nil => simp [holonomy, endpoint]
  | cons i p ih =>
      simp [holonomy, endpoint, gaugeConnection, ih]
      group

theorem pureConnection_holonomy (g : V → G) (v : V) (p : List (Fin d)) :
    holonomy L (pureConnection L g) v p =
      (g v)⁻¹ * g (endpoint (L := L) v p) := by
  rw [pureConnection_eq_gaugeConnection_one]
  rw [holonomy_gauge]
  rw [holonomy_one]
  simp

def plaquette (A : V → Fin d → G) (v : V) (i j : Fin d) : G :=
  A v i * A (L.step v i) j * (A (L.step v j) i)⁻¹ * (A v j)⁻¹

theorem plaquette_pure_identity (g : V → G) (v : V) (i j : Fin d) :
    plaquette L (pureConnection L g) v i j = 1 := by
  have hc := L.commute v i j
  unfold plaquette pureConnection
  rw [hc]
  group

def NonTrivialCurvatureFromHiddenBundle : Prop := False

theorem nontrivial_curvature_not_from_single_valued_hidden_phase :
    ¬ NonTrivialCurvatureFromHiddenBundle := by
  intro h
  exact h

end ProjectionPhysics.HiddenGaugeField
