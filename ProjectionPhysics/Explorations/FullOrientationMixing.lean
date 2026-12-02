import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HalfModeThreeEmbedding
import ProjectionPhysics.Explorations.TiltedPMNSProbe

namespace ProjectionPhysics.FullOrientationMixing

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.PlaneNormalLadder
open ProjectionPhysics.HalfModeThreeEmbedding
open ProjectionPhysics.TiltedPMNSProbe

abbrev Dir := PlaneNormalDirection
abbrev DirVector := ProjectionPhysics.HiddenFiberSpectrum.HiddenVector Dir

structure FullOrientation where
  sources : Dir → DirVector
  source_orthonormal : ∀ a b : Dir,
    ProjectionPhysics.HiddenFiberSpectrum.dot (sources a) (sources b) =
      if a = b then 1 else 0

noncomputable def fullFlavourSpectrum (E : EmbeddingPackage) (O : FullOrientation) :
    FlavourSpectrum Dir Dir Dir :=
  { basis := canonicalBasis (directionWeight E.hc E.velocity)
      (directionWeight_nonneg E.hc E.velocity)
    sources := O.sources
    source_orthonormal := O.source_orthonormal }

theorem full_pmns_row_unitary (E : EmbeddingPackage) (O : FullOrientation) :
    rowUnitaryReal (pmns (fullFlavourSpectrum E O)) := by
  exact pmns_row_unitary (fullFlavourSpectrum E O)

lemma pmns_full_apply (E : EmbeddingPackage) (O : FullOrientation) (a k : Dir) :
    pmns (fullFlavourSpectrum E O) a k = O.sources a k := by
  unfold pmns fullFlavourSpectrum canonicalBasis
  rw [dot_dirVector]

noncomputable def tiltedOrientation (φ : ℝ) : FullOrientation :=
  { sources := tiltedSource φ
    source_orthonormal := tiltedSource_orthonormal φ }

theorem tiltedOrientation_third_decouples (E : EmbeddingPackage) (φ : ℝ) :
    pmns (fullFlavourSpectrum E (tiltedOrientation φ)) .normal .planeX = 0 ∧
    pmns (fullFlavourSpectrum E (tiltedOrientation φ)) .normal .planeY = 0 ∧
    pmns (fullFlavourSpectrum E (tiltedOrientation φ)) .planeX .normal = 0 ∧
    pmns (fullFlavourSpectrum E (tiltedOrientation φ)) .planeY .normal = 0 := by
  have h := tilted_pmns_third_decouples E φ
  have h1 : pmns (tiltedFlavourSpectrum E φ) .normal .planeX = 0 := h.1
  have h2 : pmns (tiltedFlavourSpectrum E φ) .normal .planeY = 0 := h.2.1
  have h4 : pmns (tiltedFlavourSpectrum E φ) .planeX .normal = 0 := h.2.2.2.1
  have h5 : pmns (tiltedFlavourSpectrum E φ) .planeY .normal = 0 := h.2.2.2.2
  simpa [tiltedOrientation, fullFlavourSpectrum, tiltedFlavourSpectrum] using
    ⟨h1, h2, h4, h5⟩

noncomputable def pythagoreanSources : Dir → DirVector
  | .planeX => fun d =>
      if d = .planeX then (3 / 5 : ℝ)
      else if d = .normal then (4 / 5 : ℝ)
      else 0
  | .planeY => dirVector .planeY
  | .normal => fun d =>
      if d = .planeX then -(4 / 5 : ℝ)
      else if d = .normal then (3 / 5 : ℝ)
      else 0

lemma pythagoreanSources_orthonormal :
    ∀ a b : Dir,
      ProjectionPhysics.HiddenFiberSpectrum.dot (pythagoreanSources a) (pythagoreanSources b) =
        if a = b then 1 else 0 := by
  intro a b
  cases a <;> cases b
  · rw [dot_eq_three]
    simp [pythagoreanSources]
    norm_num
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources]
    norm_num
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources]
    norm_num
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources]
    norm_num

noncomputable def pythagoreanOrientation : FullOrientation :=
  { sources := pythagoreanSources
    source_orthonormal := pythagoreanSources_orthonormal }

theorem pythagorean_pmns_entries (E : EmbeddingPackage) :
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeX .planeX = 3 / 5 ∧
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeX .normal = 4 / 5 ∧
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .normal .planeX = -(4 / 5) ∧
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .normal .normal = 3 / 5 ∧
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeY .planeY = 1 := by
  have h1 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeX .planeX = 3 / 5 := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  have h2 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeX .normal = 4 / 5 := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  have h3 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .normal .planeX = -(4 / 5) := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  have h4 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .normal .normal = 3 / 5 := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  have h5 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeY .planeY = 1 := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources, dirVector]
  exact ⟨h1, h2, h3, h4, h5⟩

theorem full_orientation_gives_third_mixing (E : EmbeddingPackage) :
    ∃ O : FullOrientation,
      pmns (fullFlavourSpectrum E O) .normal .planeX ≠ 0 ∧
      pmns (fullFlavourSpectrum E O) .planeX .normal ≠ 0 := by
  refine ⟨pythagoreanOrientation, ?_, ?_⟩
  · rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  · rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]

def FullOrientationDerivesObservedPMNS : Prop := False

theorem full_orientation_not_derive_observed_pmns :
    ¬ FullOrientationDerivesObservedPMNS := by
  intro h
  exact h

end ProjectionPhysics.FullOrientationMixing
