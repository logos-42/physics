import ProjectionPhysics.Archive.Definitions

namespace ProjectionPhysics

theorem kernel_add_closed {S V : Type} [Add S] [Add V] [Zero V]
    (π : S → V) (hadd : ∀ a b : S, π (a + b) = π a + π b)
    (hzero : ∀ v : V, 0 + v = v)
    {a b : S} (ha : π a = 0) (hb : π b = 0) :
    π (a + b) = 0 := by
  rw [hadd, ha, hb]
  exact hzero 0

theorem kernel_contains_zero {S V : Type} [Zero S] [Zero V]
    (π : S → V) (h0 : π (0 : S) = 0) :
    π (0 : S) = 0 := h0

theorem observables_depend_only_on_image {S V : Type} [Add S] [Add V] [Zero V]
    (π : S → V) (hadd : ∀ a b : S, π (a + b) = π a + π b)
    (hzero : ∀ v : V, v + 0 = v)
    (s_im s_ker : S) (hker : π s_ker = 0) :
    π (s_im + s_ker) = π s_im := by
  rw [hadd, hker]
  exact hzero (π s_im)

theorem nontrivial_kernel_gives_internal_degree {S V : Type} [Zero S] [Zero V]
    (π : S → V) (h0 : π (0 : S) = 0)
    (hnontriv : ∃ s : S, s ≠ 0 ∧ π s = 0) :
    ∃ a b : S, π a = 0 ∧ π b = 0 ∧ a ≠ b := by
  rcases hnontriv with ⟨s, hs_ne, hs_ker⟩
  refine ⟨s, (0 : S), hs_ker, h0, ?_⟩
  simpa using hs_ne

theorem left_inverse_of_injective {S V : Type} [Nonempty S]
    (ι : S → V) (hι : Function.Injective ι) :
    ∃ π : V → S, ∀ s : S, π (ι s) = s := by
  classical
  let π : V → S := fun v =>
    if h : ∃ s : S, ι s = v then Classical.choose h else Classical.choice (inferInstance : Nonempty S)
  refine ⟨π, ?_⟩
  intro s
  have hπ : ∃ s' : S, ι s' = ι s := ⟨s, rfl⟩
  simp [π, hπ]
  apply hι
  exact Classical.choose_spec hπ

theorem pair_embed_injective {A S : Type} (P : ProjectionPair A S) :
    Function.Injective P.embed := by
  intro a₁ a₂ h
  have h₁ : P.proj (P.embed a₁) = P.proj (P.embed a₂) := congrArg P.proj h
  simpa [P.left_inverse] using h₁

end ProjectionPhysics
