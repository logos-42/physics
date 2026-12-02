import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenSourceCoupling
import ProjectionPhysics.Explorations.CompactHiddenFiberMode
import ProjectionPhysics.Explorations.FullOrientationMixing
import ProjectionPhysics.Explorations.PlaneNormalLadder
import ProjectionPhysics.Explorations.HiddenFiberSpectrum

namespace ProjectionPhysics.HiddenSourceSpectrum

open scoped BigOperators

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.HiddenSourceCoupling
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.FullOrientationMixing
open ProjectionPhysics.PlaneNormalLadder
open ProjectionPhysics.NeutralHiddenOscillation

abbrev Dir := PlaneNormalDirection
abbrev DirVector := ProjectionPhysics.HiddenFiberSpectrum.HiddenVector Dir

structure HiddenSourceSpectrum (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] where
  basis : SpectralBasis ι κ

def finDirEquiv : Fin 3 ≃ Dir where
  toFun := finDir
  invFun := fun d => match d with
    | .planeX => 0
    | .planeY => 1
    | .normal => 2
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro d
    cases d <;> rfl

def spectrumVibration {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (k : κ) : HiddenVibration ι :=
  { amplitude := S.basis.modes k
    freqSq := S.basis.eigenvalues k
    freqSq_nonneg := S.basis.eigenvalue_nonneg k
    nonzero := by
      by_contra h
      push Not at h
      have hdot : dot (S.basis.modes k) (S.basis.modes k) = 0 := by
        simp [dot, h]
      have horth := S.basis.orthonormal k k
      simp at horth
      rw [horth] at hdot
      norm_num at hdot }

noncomputable def reverseSpectrumVibration {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (k : κ) : HiddenVibration ι :=
  reverseVibration (spectrumVibration S k)

theorem reverseSpectrumVibration_amplitude {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (k : κ) :
    (reverseSpectrumVibration S k).amplitude = fun i => -(S.basis.modes k i) := by
  rfl

theorem reverseSpectrumVibration_mass {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (k : κ) :
    vibrationMassSq (reverseSpectrumVibration S k) = vibrationMassSq (spectrumVibration S k) := by
  exact reverseVibration_mass (spectrumVibration S k)

noncomputable def halfAngleAmplitude : Fin 1 → ℝ := (halfAngleCompactMode 1).amplitude

theorem halfAngleAmplitude_nonzero : ∃ i : Fin 1, halfAngleAmplitude i ≠ 0 := by
  exact (halfAngleCompactMode 1).nonzero

theorem spectralProjection_orthonormal {ι κ α : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (S : HiddenSourceSpectrum ι κ) (r : α → κ) (hr : Function.Injective r) :
    ∀ a b : α, dot (S.basis.modes (r a)) (S.basis.modes (r b)) =
      if a = b then 1 else 0 := by
  intro a b
  rw [S.basis.orthonormal]
  by_cases hab : a = b
  · subst b
    simp
  · have hrab : r a ≠ r b := fun h => hab (hr h)
    simp [hab, hrab]

noncomputable def spectralFlavourSpectrum {ι κ α : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (S : HiddenSourceSpectrum ι κ) (r : α → κ) (hr : Function.Injective r) :
    FlavourSpectrum ι α κ :=
  { basis := S.basis
    sources := fun a => S.basis.modes (r a)
    source_orthonormal := spectralProjection_orthonormal S r hr }

theorem spectralSource_pmns_row_unitary {ι κ α : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (S : HiddenSourceSpectrum ι κ) (r : α → κ) (hr : Function.Injective r) :
    rowUnitaryReal (pmns (spectralFlavourSpectrum S r hr)) := by
  exact pmns_row_unitary (spectralFlavourSpectrum S r hr)

def spectralDirSources {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (e : ι ≃ Dir) : Dir → DirVector :=
  fun a d => S.basis.modes (r a) (e.symm d)

lemma dot_equiv {ι : Type} [Fintype ι] (e : ι ≃ Dir) (u v : ι → ℝ) :
    dot (fun d : Dir => u (e.symm d)) (fun d : Dir => v (e.symm d)) = dot u v := by
  unfold dot
  let f : Dir → ι := e.symm
  have hsum : (Finset.univ.sum fun d : Dir => u (f d) * v (f d)) =
      Finset.univ.sum fun i : ι => u i * v i := by
    exact (Fintype.sum_equiv e (fun i => u i * v i) (fun d => u (e.symm d) * v (e.symm d)) (by
      intro i
      simp)).symm
  exact hsum

theorem spectralDirSources_orthonormal {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) :
    ∀ a b : Dir, dot (spectralDirSources S r e a) (spectralDirSources S r e b) =
      if a = b then 1 else 0 := by
  intro a b
  unfold spectralDirSources
  rw [dot_equiv]
  rw [S.basis.orthonormal]
  by_cases hab : a = b
  · subst b
    simp
  · have hrab : r a ≠ r b := fun h => hab (hr h)
    simp [hab, hrab]

noncomputable def spectralOrientation {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) : FullOrientation :=
  { sources := spectralDirSources S r e
    source_orthonormal := spectralDirSources_orthonormal S r hr e }

theorem spectralOrientation_row_unitary {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) (E : HalfModeThreeEmbedding.EmbeddingPackage) :
    rowUnitaryReal (pmns (fullFlavourSpectrum E (spectralOrientation S r hr e))) := by
  exact full_pmns_row_unitary E (spectralOrientation S r hr e)

def spectralCycles {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (e : ι ≃ Dir) : Dir → HiddenCycle 3 :=
  fun a i => S.basis.modes (r a) (e.symm (finDirEquiv i))

theorem project_spectralCycles {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (e : ι ≃ Dir) (a d : Dir) :
    projectCycle finDir (spectralCycles S r e a) d = spectralDirSources S r e a d := by
  classical
  unfold projectCycle spectralCycles spectralDirSources
  cases d <;> simp [finDir, finDirEquiv, Fin.sum_univ_three]

theorem spectralCycles_orthonormal {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) :
    ∀ a b : Dir, dot (projectCycle finDir (spectralCycles S r e a))
      (projectCycle finDir (spectralCycles S r e b)) = if a = b then 1 else 0 := by
  intro a b
  have ha : projectCycle finDir (spectralCycles S r e a) = spectralDirSources S r e a := by
    funext d
    exact project_spectralCycles S r e a d
  have hb : projectCycle finDir (spectralCycles S r e b) = spectralDirSources S r e b := by
    funext d
    exact project_spectralCycles S r e b d
  rw [ha, hb]
  exact spectralDirSources_orthonormal S r hr e a b

noncomputable def spectralSourceData {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) : HiddenSourceData 3 :=
  { dir := finDir
    cycles := spectralCycles S r e
    projection_orthonormal := spectralCycles_orthonormal S r hr e }

theorem spectralSourceData_sources {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) :
    (fullOrientationOf (spectralSourceData S r hr e)).sources = spectralDirSources S r e := by
  change (fun a : Dir => projectCycle finDir (spectralCycles S r e a)) = spectralDirSources S r e
  funext a d
  exact project_spectralCycles S r e a d

theorem fullOrientationOf_spectralSourceData {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) :
    fullOrientationOf (spectralSourceData S r hr e) = spectralOrientation S r hr e := by
  unfold fullOrientationOf spectralOrientation
  congr 1
  exact spectralSourceData_sources S r hr e

theorem spectralSourceData_row_unitary {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) (E : HalfModeThreeEmbedding.EmbeddingPackage) :
    rowUnitaryReal (pmns (fullFlavourSpectrum E (fullOrientationOf (spectralSourceData S r hr e)))) := by
  rw [fullOrientationOf_spectralSourceData S r hr e]
  exact spectralOrientation_row_unitary S r hr e E

theorem reverseSpectrum_source {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (a : Dir) :
    (reverseVibration (spectrumVibration S (r a))).amplitude = fun i => -(S.basis.modes (r a) i) := by
  rfl

end ProjectionPhysics.HiddenSourceSpectrum
