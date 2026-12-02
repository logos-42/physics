import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenSourceSpectrum
import ProjectionPhysics.Explorations.HiddenFiberSpectrum
import ProjectionPhysics.Explorations.HiddenSourceCoupling

namespace ProjectionPhysics.SpectralSelectionRule

open scoped BigOperators

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.HiddenSourceSpectrum
open ProjectionPhysics.HiddenSourceCoupling

structure ExactSpectralSources {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (α : Type) where
  sources : α → ProjectionPhysics.HiddenFiberSpectrum.HiddenVector ι
  exists_mode : ∀ a : α, ∃ k : κ, sources a = S.basis.modes k

noncomputable def selectionRule {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} (E : ExactSpectralSources S α) : α → κ :=
  fun a => Classical.choose (E.exists_mode a)

theorem selectionRule_spec {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} (E : ExactSpectralSources S α) (a : α) :
    E.sources a = S.basis.modes (selectionRule E a) := by
  exact Classical.choose_spec (E.exists_mode a)

theorem mode_index_unique_of_source {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} (E : ExactSpectralSources S α)
    (a : α) {k l : κ}
    (hk : E.sources a = S.basis.modes k)
    (hl : E.sources a = S.basis.modes l) : k = l := by
  have hkk : dot (E.sources a) (E.sources a) = 1 := by
    rw [hk, S.basis.orthonormal]
    simp
  have hkl : dot (S.basis.modes k) (S.basis.modes l) = 1 := by
    rw [← hk, ← hl]
    exact hkk
  rw [S.basis.orthonormal] at hkl
  by_cases h : k = l
  · exact h
  · simp [h] at hkl

theorem selectionRule_unique {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} (E : ExactSpectralSources S α)
    {r : α → κ} (hr : ∀ a : α, E.sources a = S.basis.modes (r a)) :
    r = selectionRule E := by
  funext a
  exact mode_index_unique_of_source E a (hr a) (selectionRule_spec E a)

theorem selectionRule_injective {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} [DecidableEq α]
    (E : ExactSpectralSources S α)
    (hs : ∀ a b : α, dot (E.sources a) (E.sources b) = if a = b then 1 else 0) :
    Function.Injective (selectionRule E) := by
  intro a b hab
  by_contra hne
  have hmode : dot (E.sources a) (E.sources b) = 1 := by
    rw [selectionRule_spec E a, selectionRule_spec E b, hab, S.basis.orthonormal]
    simp
  have hsource : dot (E.sources a) (E.sources b) = 0 := by
    simpa [hne] using hs a b
  linarith

noncomputable def exactFlavourSpectrum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} [Fintype α] [DecidableEq α]
    (E : ExactSpectralSources S α)
    (hs : ∀ a b : α, dot (E.sources a) (E.sources b) = if a = b then 1 else 0) :
    FlavourSpectrum ι α κ :=
  { basis := S.basis
    sources := E.sources
    source_orthonormal := hs }

theorem exactFlavourSpectrum_pmns_delta {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} [Fintype α] [DecidableEq α]
    (E : ExactSpectralSources S α)
    (hs : ∀ a b : α, dot (E.sources a) (E.sources b) = if a = b then 1 else 0)
    (a : α) (k : κ) :
    pmns (exactFlavourSpectrum E hs) a k = if k = selectionRule E a then 1 else 0 := by
  unfold pmns exactFlavourSpectrum
  change dot (E.sources a) (S.basis.modes k) = if k = selectionRule E a then 1 else 0
  rw [selectionRule_spec E a]
  rw [S.basis.orthonormal]
  by_cases h : k = selectionRule E a
  · subst k
    simp
  · have h' : selectionRule E a ≠ k := by
      intro hsk
      exact h hsk.symm
    simp [h, h']

theorem exactFlavourSpectrum_pmns_row_unitary {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} [Fintype α] [DecidableEq α]
    (E : ExactSpectralSources S α)
    (hs : ∀ a b : α, dot (E.sources a) (E.sources b) = if a = b then 1 else 0) :
    rowUnitaryReal (pmns (exactFlavourSpectrum E hs)) := by
  exact pmns_row_unitary (exactFlavourSpectrum E hs)

def SpecificGenerationCorrespondence : Prop := False

theorem not_derive_specific_generation_correspondence :
    ¬ SpecificGenerationCorrespondence := by
  intro h
  exact h

end ProjectionPhysics.SpectralSelectionRule
