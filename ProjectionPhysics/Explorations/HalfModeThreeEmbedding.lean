import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenFiberSpectrum
import ProjectionPhysics.Explorations.CompactHiddenFiberMode
import ProjectionPhysics.Explorations.ContinuousVelocityEmbedding
import ProjectionPhysics.Explorations.PlaneNormalLadder
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.HalfModeThreeEmbedding

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.ContinuousVelocityEmbedding
open ProjectionPhysics.PlaneNormalLadder
open ProjectionPhysics.VibrationStatistics

abbrev Dir := PlaneNormalDirection
abbrev DirVector := ProjectionPhysics.HiddenFiberSpectrum.HiddenVector Dir

def dirVector (d : Dir) : DirVector :=
  fun e => if d = e then 1 else 0

lemma dot_dirVector (u : DirVector) (d : Dir) :
    ProjectionPhysics.HiddenFiberSpectrum.dot u (dirVector d) = u d := by
  unfold dirVector
  simp [ProjectionPhysics.HiddenFiberSpectrum.dot]

lemma normSq_dirVector (d : Dir) :
    ProjectionPhysics.HiddenFiberSpectrum.normSq (dirVector d) = 1 := by
  unfold dirVector
  simp [ProjectionPhysics.HiddenFiberSpectrum.normSq]

lemma dirVector_orthonormal (d e : Dir) :
    ProjectionPhysics.HiddenFiberSpectrum.dot (dirVector d) (dirVector e) =
      if d = e then 1 else 0 := by
  unfold dirVector
  by_cases h : d = e
  · subst h
    simp [ProjectionPhysics.HiddenFiberSpectrum.dot]
  · simp [ProjectionPhysics.HiddenFiberSpectrum.dot, h]

lemma dirVector_parseval (u v : DirVector) :
    ProjectionPhysics.HiddenFiberSpectrum.dot u v =
      ∑ k : Dir,
        ProjectionPhysics.HiddenFiberSpectrum.dot u (dirVector k) *
          ProjectionPhysics.HiddenFiberSpectrum.dot v (dirVector k) := by
  classical
  rw [show (∑ k : Dir,
        ProjectionPhysics.HiddenFiberSpectrum.dot u (dirVector k) *
          ProjectionPhysics.HiddenFiberSpectrum.dot v (dirVector k)) =
        ProjectionPhysics.HiddenFiberSpectrum.dot u (dirVector (.planeX)) *
          ProjectionPhysics.HiddenFiberSpectrum.dot v (dirVector (.planeX)) +
        ProjectionPhysics.HiddenFiberSpectrum.dot u (dirVector (.planeY)) *
          ProjectionPhysics.HiddenFiberSpectrum.dot v (dirVector (.planeY)) +
        ProjectionPhysics.HiddenFiberSpectrum.dot u (dirVector (.normal)) *
          ProjectionPhysics.HiddenFiberSpectrum.dot v (dirVector (.normal)) by
      rw [show (Finset.univ : Finset Dir) = {.planeX, .planeY, .normal} by rfl]
      simp
      ring]
  rw [dot_dirVector, dot_dirVector, dot_dirVector, dot_dirVector, dot_dirVector, dot_dirVector]
  unfold ProjectionPhysics.HiddenFiberSpectrum.dot
  rw [show (Finset.univ : Finset Dir) = {.planeX, .planeY, .normal} by rfl]
  simp
  ring

noncomputable def canonicalBasis (weights : Dir → ℝ)
    (hnonneg : ∀ d, 0 ≤ weights d) :
    SpectralBasis Dir Dir where
  modes := dirVector
  eigenvalues := weights
  eigenvalue_nonneg := hnonneg
  orthonormal := dirVector_orthonormal
  parseval := dirVector_parseval

noncomputable def directionWeight {c : ℝ} (_hc : c ≠ 0) (v : RealSpaceVelocity c) :
    Dir → ℝ
  | .planeX => v.x ^ 2 / c ^ 2
  | .planeY => v.y ^ 2 / c ^ 2
  | .normal => v.z ^ 2 / c ^ 2

theorem directionWeight_nonneg {c : ℝ} (hc : c ≠ 0) (v : RealSpaceVelocity c)
    (d : Dir) : 0 ≤ directionWeight hc v d := by
  cases d <;>
    unfold directionWeight <;>
    positivity

noncomputable def halfModeOnDirections (c : ℝ) : CompactFiberMode Dir :=
  { amplitude := fun _ => 1
    radius := 1
    radius_pos := by norm_num
    speed := c
    modeIndex := 1
    hiddenPhase := halfAngleHelix
    closure := by
      have hs : modeClosureSign (1 : ℤ) = -1 := by
        norm_num [modeClosureSign, not_even_one_int]
      simpa [IsFermionicF, hs] using halfAngleHelix_fermionic
    nonzero := by
      refine ⟨.planeX, ?_⟩
      norm_num }

theorem halfModeOnDirections_fermionic (c : ℝ) :
    IsFermionicF (halfModeOnDirections c).hiddenPhase := by
  have hodd : ¬ Even (halfModeOnDirections c).modeIndex := by
    norm_num [halfModeOnDirections]
  exact compactMode_fermionic (halfModeOnDirections c) hodd

structure EmbeddingPackage where
  c : ℝ
  hc : c ≠ 0
  velocity : RealSpaceVelocity c
  baseMode : CompactFiberMode Dir
  baseFermionic : IsFermionicF baseMode.hiddenPhase

noncomputable def embeddingFromVelocity {c : ℝ} (hc : c ≠ 0) (v : RealSpaceVelocity c) :
    EmbeddingPackage :=
  { c := c
    hc := hc
    velocity := v
    baseMode := halfModeOnDirections c
    baseFermionic := halfModeOnDirections_fermionic c }

noncomputable def flavourSpectrumOf (E : EmbeddingPackage) :
    FlavourSpectrum Dir Dir Dir :=
  { basis := canonicalBasis (directionWeight E.hc E.velocity)
      (directionWeight_nonneg E.hc E.velocity)
    sources := dirVector
    source_orthonormal := dirVector_orthonormal }

theorem pmns_of_embedding_is_identity (E : EmbeddingPackage) (a k : Dir) :
    pmns (flavourSpectrumOf E) a k = if a = k then 1 else 0 := by
  unfold pmns flavourSpectrumOf canonicalBasis
  rw [dot_dirVector]
  rfl

theorem embedding_pmns_row_unitary (E : EmbeddingPackage) :
    rowUnitaryReal (pmns (flavourSpectrumOf E)) := by
  exact pmns_row_unitary (flavourSpectrumOf E)

theorem modeMassSq_eq_directionWeight (E : EmbeddingPackage)
    (d : Dir) :
    modeMassSq (flavourSpectrumOf E).basis d = directionWeight E.hc E.velocity d := by
  unfold modeMassSq flavourSpectrumOf canonicalBasis
  rw [normSq_dirVector]
  ring

def ThreeMixingsFromEmbedding : Prop := False

theorem three_mixings_not_derived : ¬ ThreeMixingsFromEmbedding := by
  intro h
  exact h

end ProjectionPhysics.HalfModeThreeEmbedding
