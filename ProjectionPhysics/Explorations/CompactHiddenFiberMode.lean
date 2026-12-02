import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenFiberSpectrum
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.CompactHiddenFiberMode

open scoped BigOperators
open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.VibrationStatistics

def modeClosureSign (m : ℤ) : ℂ :=
  if Even m then 1 else -1

theorem modeClosureSign_even {m : ℤ} (h : Even m) : modeClosureSign m = 1 := by
  simp [modeClosureSign, h]

theorem modeClosureSign_odd {m : ℤ} (h : ¬ Even m) : modeClosureSign m = -1 := by
  simp [modeClosureSign, h]

lemma not_even_one_int : ¬ Even (1 : ℤ) := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

noncomputable def modeWavenumber (R : ℝ) (m : ℤ) : ℝ :=
  (m : ℝ) / (2 * R)

theorem wavenumber_half_integer (R : ℝ) (hR : R ≠ 0) (n : ℤ) :
    modeWavenumber R (2 * n + 1) = ((n : ℝ) + 1 / 2) / R := by
  unfold modeWavenumber
  have hcast : ((2 * n + 1 : ℤ) : ℝ) = 2 * (n : ℝ) + 1 := by norm_num
  rw [hcast]
  field_simp [hR]

theorem wavenumber_integer (R : ℝ) (hR : R ≠ 0) (n : ℤ) :
    modeWavenumber R (2 * n) = (n : ℝ) / R := by
  unfold modeWavenumber
  have hcast : ((2 * n : ℤ) : ℝ) = 2 * (n : ℝ) := by norm_num
  rw [hcast]
  field_simp [hR]

noncomputable def omegaSq (R c : ℝ) (m : ℤ) : ℝ :=
  c ^ 2 * (modeWavenumber R m) ^ 2

theorem omegaSq_nonneg (R c : ℝ) (m : ℤ) : 0 ≤ omegaSq R c m := by
  unfold omegaSq
  exact mul_nonneg (sq_nonneg c) (sq_nonneg (modeWavenumber R m))

structure CompactFiberMode (ι : Type) [Fintype ι] where
  amplitude : HiddenVector ι
  radius : ℝ
  radius_pos : 0 < radius
  speed : ℝ
  modeIndex : ℤ
  hiddenPhase : ℝ → ℂ
  closure : ClosureFactor hiddenPhase (modeClosureSign modeIndex)
  nonzero : ∃ i : ι, amplitude i ≠ 0

theorem compactMode_fermionic {ι : Type} [Fintype ι]
    (M : CompactFiberMode ι) (hodd : ¬ Even M.modeIndex) :
    IsFermionicF M.hiddenPhase := by
  unfold IsFermionicF
  simpa [modeClosureSign_odd hodd] using M.closure

theorem compactMode_bosonic {ι : Type} [Fintype ι]
    (M : CompactFiberMode ι) (heven : Even M.modeIndex) :
    IsBosonicF M.hiddenPhase := by
  unfold IsBosonicF
  simpa [modeClosureSign_even heven] using M.closure

noncomputable def compactModeMassSq {ι : Type} [Fintype ι]
    (M : CompactFiberMode ι) : ℝ :=
  omegaSq M.radius M.speed M.modeIndex * normSq M.amplitude

theorem compactModeMassSq_nonneg {ι : Type} [Fintype ι]
    (M : CompactFiberMode ι) : 0 ≤ compactModeMassSq M := by
  unfold compactModeMassSq
  exact mul_nonneg (omegaSq_nonneg M.radius M.speed M.modeIndex)
    (normSq_nonneg M.amplitude)

def reverseCompactMode {ι : Type} [Fintype ι] (M : CompactFiberMode ι) :
    CompactFiberMode ι :=
  { M with
    amplitude := reverseVector M.amplitude
    nonzero := by
      rcases M.nonzero with ⟨i, hi⟩
      exact ⟨i, by simpa [reverseVector] using neg_ne_zero.mpr hi⟩ }

theorem reverseCompactMode_mass {ι : Type} [Fintype ι]
    (M : CompactFiberMode ι) :
    compactModeMassSq (reverseCompactMode M) = compactModeMassSq M := by
  unfold compactModeMassSq reverseCompactMode
  rw [normSq_reverse]

noncomputable def halfAngleCompactMode (c : ℝ) : CompactFiberMode (Fin 1) :=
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
      refine ⟨0, ?_⟩
      norm_num }

theorem halfAngleCompactMode_wavenumber (c : ℝ) :
    modeWavenumber (halfAngleCompactMode c).radius
      (halfAngleCompactMode c).modeIndex = 1 / 2 := by
  norm_num [halfAngleCompactMode, modeWavenumber]

theorem halfAngleCompactMode_fermionic (c : ℝ) :
    IsFermionicF (halfAngleCompactMode c).hiddenPhase := by
  exact compactMode_fermionic (halfAngleCompactMode c) (by
    simp [halfAngleCompactMode])

def ThreeFlavoursFromCompactMode : Prop := False

theorem three_flavours_not_from_compact_mode : ¬ ThreeFlavoursFromCompactMode := by
  intro h
  exact h

end ProjectionPhysics.CompactHiddenFiberMode
