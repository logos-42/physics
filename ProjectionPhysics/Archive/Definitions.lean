namespace ProjectionPhysics

def KernelOf {S V : Type} [Zero V] (π : S → V) : Type :=
  { s : S // π s = 0 }

def ImageOf {S V : Type} (π : S → V) : Type :=
  { v : V // ∃ s : S, π s = v }

def InfoPreserving {S V : Type} (π : S → V) (σS : S → S) (σV : V → V) : Prop :=
  ∀ s : S, π (σS s) = σV (π s)

def InvariantUnder {S : Type} (I : S → Int) (σ : S → S) : Prop :=
  ∀ s : S, I (σ s) = I s

def ObservationallyEquivalent {S V : Type} (π : S → V) (s₁ s₂ : S) : Prop :=
  π s₁ = π s₂

def IsObservable {S V : Type} (π : S → V) (I : S → Int) : Prop :=
  ∀ s₁ s₂ : S, π s₁ = π s₂ → I s₁ = I s₂

abbrev BilinearForm (V : Type) : Type := V → V → Int

def quadOfBilinear {V : Type} (B : BilinearForm V) : V → Int :=
  fun v => B v v

def OnNullCone {V : Type} (Q : V → Int) (p : V) : Prop :=
  Q p = 0

structure ProjectionPair (A S : Type) where
  embed : A → S
  proj  : S → A
  left_inverse : ∀ a : A, proj (embed a) = a

end ProjectionPhysics
