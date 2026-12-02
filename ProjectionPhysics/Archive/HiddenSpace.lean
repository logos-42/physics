import ProjectionPhysics.Archive.LinearAlgebra

namespace ProjectionPhysics

structure HiddenVector (S V : Type) (π : S → V) where
  source : S
  observed : Option V
  consistency : ∀ v : V, observed = some v → π source = v

def hvUnprojected {S V : Type} (π : S → V) (s : S) : HiddenVector S V π :=
  ⟨s, none, by intro v h; cases h⟩

def hvProjected {S V : Type} (π : S → V) (s : S) : HiddenVector S V π :=
  ⟨s, some (π s), by intro v hv; cases hv; rfl⟩

theorem projection_generates_state {S V : Type} (π : S → V) (s : S) :
    (hvProjected π s).observed = some (π s) :=
  rfl

theorem state_generation {S V : Type} (π : S → V) (s : S) :
    ∃ hv : HiddenVector S V π, hv.observed = some (π s) := by
  refine ⟨hvProjected π s, rfl⟩

theorem stateless_form_exists {S V : Type} (π : S → V) (s : S) :
    ∃ hv : HiddenVector S V π, hv.observed = none := by
  refine ⟨hvUnprojected π s, rfl⟩

theorem state_consistency {S V : Type} (π : S → V) (hv : HiddenVector S V π) :
    ∀ v : V, hv.observed = some v → π hv.source = v :=
  hv.consistency

theorem projected_consistent {S V : Type} (π : S → V) (s : S) :
    π (hvProjected π s).source = π s :=
  rfl

theorem distinct_projections_distinct_states {S V : Type} (π₁ π₂ : S → V) (s : S)
    (hdiff : π₁ s ≠ π₂ s) :
    (hvProjected π₁ s).observed ≠ (hvProjected π₂ s).observed := by
  intro h
  have h1 : (hvProjected π₁ s).observed = some (π₁ s) := rfl
  have h2 : (hvProjected π₂ s).observed = some (π₂ s) := rfl
  rw [h1, h2] at h
  injection h with hπ
  exact hdiff hπ

def imProj (z : ℂ) : Int := z.im

theorem re_im_proj_distinguish : ∃ z : ℂ, reProj z ≠ imProj z := by
  refine ⟨cI, ?_⟩
  simp [reProj, imProj]

theorem cI_has_two_states :
    (hvProjected reProj cI).observed = some 0 ∧
    (hvProjected imProj cI).observed = some 1 := by
  constructor <;> rfl

def realEmbed (a : Int) : ℂ := ⟨a, 0⟩

def hiddenReProj (z : ℂ) : ℂ := realEmbed (reProj z)

theorem hiddenReProj_re : (hiddenReProj z).re = z.re := rfl

theorem hiddenReProj_im : (hiddenReProj z).im = 0 := rfl

theorem hiddenReProj_idempotent (z : ℂ) : hiddenReProj (hiddenReProj z) = hiddenReProj z := by
  apply ℂ.ext <;> simp [hiddenReProj, realEmbed, reProj]

theorem hiddenReProj_add (x y : ℂ) :
    hiddenReProj (x + y) = hiddenReProj x + hiddenReProj y := by
  apply ℂ.ext <;> simp [hiddenReProj, realEmbed, reProj]

theorem hiddenReProj_smul (a : Int) (x : ℂ) :
    hiddenReProj (cSmul a x) = cSmul a (hiddenReProj x) := by
  apply ℂ.ext <;> simp [hiddenReProj, realEmbed, cSmul, reProj]

theorem hiddenReProj_linear : LinearMap cVecSpace cVecSpace hiddenReProj := by
  constructor
  · exact hiddenReProj_add
  · intro a x
    apply ℂ.ext <;> simp [hiddenReProj, realEmbed, cSmul, cVecSpace, reProj]

theorem hiddenReProj_preserves_observation (z : ℂ) :
    reProj (hiddenReProj z) = reProj z :=
  rfl

theorem hiddenReProj_kernel_iff (z : ℂ) : hiddenReProj z = 0 ↔ z.re = 0 := by
  constructor
  · intro h
    have hre := congrArg (fun w : ℂ => w.re) h
    simp [hiddenReProj, realEmbed] at hre
    exact hre
  · intro hzr
    apply ℂ.ext
    · simpa [hiddenReProj, realEmbed, reProj] using hzr
    · rfl

theorem direction_emerges_from_projection (z : ℂ) :
    z = cSmul (reProj z) 1 + cSmul (imProj z) cI := by
  simpa [imProj, reProj] using cOrthogonalDecomp z

end ProjectionPhysics
