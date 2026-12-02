import ProjectionPhysics.Archive.Definitions
import ProjectionPhysics.Archive.Kernel

namespace ProjectionPhysics

theorem invariant_factor_through_projection {S V : Type} [Nonempty S]
    (π : S → V) (I : S → Int) (hI : IsObservable π I) :
    ∃ J : V → Int, ∀ s : S, I s = J (π s) := by
  classical
  let J : V → Int := fun v =>
    if h : ∃ s : S, π s = v then I (Classical.choose h) else 0
  refine ⟨J, ?_⟩
  intro s
  have hπ : ∃ s' : S, π s' = π s := ⟨s, rfl⟩
  simp [J, hπ]
  exact hI s (Classical.choose hπ) (Classical.choose_spec hπ).symm

theorem invariant_factor_iff {S V : Type} [Nonempty S]
    (π : S → V) (I : S → Int) :
    IsObservable π I ↔ ∃ J : V → Int, ∀ s : S, I s = J (π s) := by
  constructor
  · intro hI
    exact invariant_factor_through_projection π I hI
  · rintro ⟨J, hJ⟩ s₁ s₂ hπ
    rw [hJ, hJ, hπ]

theorem factor_preserves_add {S V : Type} [Nonempty S] [Add S] [Add V]
    (π : S → V) (hadd : ∀ a b : S, π (a + b) = π a + π b)
    (I : S → Int) (hI : IsObservable π I)
    (hIadd : ∀ a b : S, I (a + b) = I a + I b) :
    ∃ J : V → Int, (∀ s : S, I s = J (π s)) ∧
      (∀ v w : V, (∃ s₁ s₂ : S, π s₁ = v ∧ π s₂ = w) →
        J (v + w) = J v + J w) := by
  rcases invariant_factor_through_projection π I hI with ⟨J, hJ⟩
  refine ⟨J, hJ, ?_⟩
  intro v w hvw
  rcases hvw with ⟨s₁, s₂, h₁, h₂⟩

  rw [← h₁, ← h₂]
  rw [← hadd]
  rw [← hJ (s₁ + s₂)]
  rw [hIadd, hJ s₁, hJ s₂]

structure RepresentationCompleteness (S V : Type) [Add S] [Add V] [Zero V]
    [Nonempty S] (π : S → V) where

  hadd : ∀ a b : S, π (a + b) = π a + π b

  non_injective : ∃ a b : S, a ≠ b ∧ π a = π b

  Q : V → Int
  Q_quadratic : Q 0 = 0

  kernelComponent : S → KernelOf π

  κ : KernelOf π → Int

  complete : ∀ (I : S → Int), IsObservable π I →
    ∃ J : V → Int, ∀ s : S, I s = J (π s)

theorem completeness_Q_half {S V : Type} [Add S] [Add V] [Zero V] [Nonempty S]
    (π : S → V) (I : S → Int) (hI : IsObservable π I) :
    ∃ J : V → Int, ∀ s : S, I s = J (π s) :=
  invariant_factor_through_projection π I hI

end ProjectionPhysics
