import SpiralLattice.ListSum

namespace SpiralLattice

structure Link (V : Type) where
  tail : V
  head : V
  flux : Int
deriving DecidableEq, Repr

variable {V : Type} [DecidableEq V]

def Link.out (l : Link V) (x : V) : Int :=
  (if l.tail = x then l.flux else 0) - (if l.head = x then l.flux else 0)

def div (c : List (Link V)) (x : V) : Int := sumL (fun l => l.out x) c

def energy (c : List (Link V)) : Int := sumL (fun l => l.flux * l.flux) c

def absFlux (c : List (Link V)) : Int := sumL (fun l => (l.flux.natAbs : Int)) c

def ind (S : V → Bool) (x : V) : Int := if S x then 1 else 0

def netOut (c : List (Link V)) (S : V → Bool) : Int :=
  sumL (fun l => l.flux * (ind S l.tail - ind S l.head)) c

def crosses (S : V → Bool) (l : Link V) : Bool := S l.tail != S l.head

def Bipartite (p : V → Bool) (c : List (Link V)) : Prop :=
  ∀ l ∈ c, p l.tail ≠ p l.head

def sameEnds (l l' : Link V) : Prop :=
  (l.tail = l'.tail ∧ l.head = l'.head) ∨ (l.tail = l'.head ∧ l.head = l'.tail)

def Simple (c : List (Link V)) : Prop :=
  (∀ l ∈ c, l.tail ≠ l.head) ∧ c.Pairwise (fun l l' => ¬ sameEnds l l')

def Covers (vs : List V) (c : List (Link V)) : Prop :=
  vs.Nodup ∧ ∀ l ∈ c, l.tail ∈ vs ∧ l.head ∈ vs

end SpiralLattice
