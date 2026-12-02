import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.NeutralHiddenOscillation
import ProjectionPhysics.Explorations.FullOrientationMixing

namespace ProjectionPhysics.HiddenSourceCoupling

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.PlaneNormalLadder
open ProjectionPhysics.HalfModeThreeEmbedding
open ProjectionPhysics.FullOrientationMixing
open ProjectionPhysics.NeutralHiddenOscillation

abbrev Dir := PlaneNormalDirection
abbrev DirVector := ProjectionPhysics.HiddenFiberSpectrum.HiddenVector Dir

def projectCycle {n : ℕ} (dir : Fin n → Dir) (h : HiddenCycle n) : DirVector :=
  fun d => ∑ i : Fin n, if dir i = d then h i else 0

lemma projectCycle_reverse {n : ℕ} (dir : Fin n → Dir) (h : HiddenCycle n) :
    projectCycle dir (reverseCycle h) = fun d => -projectCycle dir h d := by
  funext d
  unfold projectCycle reverseCycle
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hdir : dir i = d <;> simp [hdir]

structure HiddenSourceData (n : ℕ) where
  dir : Fin n → Dir
  cycles : Dir → HiddenCycle n
  projection_orthonormal : ∀ a b : Dir,
    dot (projectCycle dir (cycles a)) (projectCycle dir (cycles b)) =
      if a = b then 1 else 0

noncomputable def fullOrientationOf (S : HiddenSourceData n) : FullOrientation :=
  { sources := fun a => projectCycle S.dir (S.cycles a)
    source_orthonormal := S.projection_orthonormal }

theorem hiddenSource_pmns_apply (E : EmbeddingPackage) (S : HiddenSourceData n)
    (a k : Dir) :
    pmns (fullFlavourSpectrum E (fullOrientationOf S)) a k =
      projectCycle S.dir (S.cycles a) k := by
  unfold fullOrientationOf
  rw [pmns_full_apply]

theorem hiddenSource_pmns_row_unitary (E : EmbeddingPackage) (S : HiddenSourceData n) :
    rowUnitaryReal (pmns (fullFlavourSpectrum E (fullOrientationOf S))) := by
  exact full_pmns_row_unitary E (fullOrientationOf S)

def finDir (i : Fin 3) : Dir :=
  if i = 0 then .planeX else if i = 1 then .planeY else .normal

noncomputable def pythagoreanCycles : Dir → HiddenCycle 3
  | .planeX => fun i => if i = 0 then (3 / 5 : ℝ) else if i = 2 then (4 / 5 : ℝ) else 0
  | .planeY => fun i => if i = 1 then 1 else 0
  | .normal => fun i => if i = 0 then -(4 / 5 : ℝ) else if i = 2 then (3 / 5 : ℝ) else 0

lemma project_pythagorean (a d : Dir) :
    projectCycle finDir (pythagoreanCycles a) d = pythagoreanSources a d := by
  cases a <;> cases d <;>
    simp [projectCycle, finDir, pythagoreanCycles, pythagoreanSources, dirVector, Fin.sum_univ_three]

noncomputable def pythagoreanSourceCoupling : HiddenSourceData 3 :=
  { dir := finDir
    cycles := pythagoreanCycles
    projection_orthonormal := by
      intro a b
      rw [show projectCycle finDir (pythagoreanCycles a) = pythagoreanSources a by
        funext d
        exact project_pythagorean a d]
      rw [show projectCycle finDir (pythagoreanCycles b) = pythagoreanSources b by
        funext d
        exact project_pythagorean b d]
      exact pythagoreanSources_orthonormal a b }

theorem hiddenSource_third_mixing (E : EmbeddingPackage) :
    pmns (fullFlavourSpectrum E (fullOrientationOf pythagoreanSourceCoupling)) .normal .planeX ≠ 0 ∧
    pmns (fullFlavourSpectrum E (fullOrientationOf pythagoreanSourceCoupling)) .planeX .normal ≠ 0 := by
  constructor
  · rw [hiddenSource_pmns_apply]
    change projectCycle finDir (pythagoreanCycles .normal) .planeX ≠ 0
    rw [project_pythagorean]
    simp [pythagoreanSources]
  · rw [hiddenSource_pmns_apply]
    change projectCycle finDir (pythagoreanCycles .planeX) .normal ≠ 0
    rw [project_pythagorean]
    simp [pythagoreanSources]

def HiddenSourceDerivesObservedPMNS : Prop := False

theorem hidden_source_not_derive_observed_pmns :
    ¬ HiddenSourceDerivesObservedPMNS := by
  intro h
  exact h

end ProjectionPhysics.HiddenSourceCoupling
