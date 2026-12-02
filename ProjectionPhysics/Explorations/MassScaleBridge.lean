import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenFiberSpectrum
import ProjectionPhysics.Explorations.CompactHiddenFiberMode
import ProjectionPhysics.Explorations.CompactPlaneAmplitude

noncomputable section
namespace ProjectionPhysics.MassScaleBridge

open scoped BigOperators
open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.CompactPlaneAmplitude

structure ScaleData where
  R : ℝ
  c : ℝ
  g : ℝ
  a : ℝ
  R_pos : 0 < R
  c_pos : 0 < c
  g_pos : 0 < g
  a_pos : 0 < a

def modeOmegaSq (D : ScaleData) (m : ℤ) : ℝ :=
  omegaSq D.R D.c m

theorem modeOmegaSq_nonneg (D : ScaleData) (m : ℤ) : 0 ≤ modeOmegaSq D m := by
  unfold modeOmegaSq
  exact omegaSq_nonneg D.R D.c m

theorem omegaSq_half_angle (R c : ℝ) (hR : R ≠ 0) :
    omegaSq R c 1 = c ^ 2 / (4 * R ^ 2) := by
  have hs := orbitalSpeedSq_half R c hR
  unfold orbitalSpeedSq at hs
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  calc
    omegaSq R c 1 = (omegaSq R c 1 * R ^ 2) / R ^ 2 := by
      field_simp [hR2]
    _ = (c ^ 2 / 4) / R ^ 2 := by rw [hs]
    _ = c ^ 2 / (4 * R ^ 2) := by ring_nf

theorem modeOmegaSq_half (D : ScaleData) :
    modeOmegaSq D 1 = D.c ^ 2 / (4 * D.R ^ 2) := by
  unfold modeOmegaSq
  exact omegaSq_half_angle D.R D.c (ne_of_gt D.R_pos)

def gap (D : ScaleData) : ℝ := 2 * D.g ^ 2 / D.a

theorem gap_pos (D : ScaleData) : 0 < gap D := by
  unfold gap
  have hg2 : 0 < D.g ^ 2 := sq_pos_of_pos D.g_pos
  exact div_pos (mul_pos (by norm_num) hg2) D.a_pos

def scale (D : ScaleData) : ℝ := gap D

theorem scale_pos (D : ScaleData) : 0 < scale D := by
  unfold scale
  exact gap_pos D

theorem scale_ne_zero (D : ScaleData) : scale D ≠ 0 := ne_of_gt (scale_pos D)

def structuralMassSq [Fintype ι] (D : ScaleData) (m : ℤ) (u : HiddenVector ι) : ℝ :=
  modeOmegaSq D m * normSq u

theorem structuralMassSq_nonneg [Fintype ι] (D : ScaleData) (m : ℤ)
    (u : HiddenVector ι) : 0 ≤ structuralMassSq D m u := by
  unfold structuralMassSq
  exact mul_nonneg (modeOmegaSq_nonneg D m) (normSq_nonneg u)

def physicalMassSq [Fintype ι] (D : ScaleData) (m : ℤ) (u : HiddenVector ι) : ℝ :=
  scale D * structuralMassSq D m u

theorem physicalMassSq_nonneg [Fintype ι] (D : ScaleData) (m : ℤ)
    (u : HiddenVector ι) : 0 ≤ physicalMassSq D m u := by
  unfold physicalMassSq
  exact mul_nonneg (le_of_lt (scale_pos D)) (structuralMassSq_nonneg D m u)

theorem halfAngle_physicalMassSq [Fintype ι] (D : ScaleData) (u : HiddenVector ι) :
    physicalMassSq D 1 u = gap D * (D.c ^ 2 / (4 * D.R ^ 2)) * normSq u := by
  unfold physicalMassSq scale structuralMassSq
  rw [modeOmegaSq_half D]
  ring

theorem physicalMassSq_ratio [Fintype ι] (D : ScaleData) (mᵢ mⱼ : ℤ)
    (uᵢ uⱼ : HiddenVector ι) :
    physicalMassSq D mᵢ uᵢ / physicalMassSq D mⱼ uⱼ =
      structuralMassSq D mᵢ uᵢ / structuralMassSq D mⱼ uⱼ := by
  unfold physicalMassSq
  rw [mul_div_mul_left _ _ (scale_ne_zero D)]

theorem physicalMassSq_ratio_omega_norm [Fintype ι] (D : ScaleData) (mᵢ mⱼ : ℤ)
    (uᵢ uⱼ : HiddenVector ι) :
    physicalMassSq D mᵢ uᵢ / physicalMassSq D mⱼ uⱼ =
      (modeOmegaSq D mᵢ * normSq uᵢ) / (modeOmegaSq D mⱼ * normSq uⱼ) := by
  rw [physicalMassSq_ratio]
  rfl

theorem physicalMassSq_ratio_same_amplitude [Fintype ι] (D : ScaleData) (mᵢ mⱼ : ℤ)
    (u : HiddenVector ι) (hN : normSq u ≠ 0) :
    physicalMassSq D mᵢ u / physicalMassSq D mⱼ u =
      modeOmegaSq D mᵢ / modeOmegaSq D mⱼ := by
  rw [physicalMassSq_ratio]
  unfold structuralMassSq
  rw [mul_div_mul_right _ _ hN]

theorem halfAngle_ratio_scale_free [Fintype ι] (D : ScaleData) (m : ℤ)
    (u : HiddenVector ι) (hN : normSq u ≠ 0) :
    physicalMassSq D 1 u / physicalMassSq D m u =
      (D.c ^ 2 / (4 * D.R ^ 2)) / modeOmegaSq D m := by
  rw [physicalMassSq_ratio_same_amplitude D 1 m u hN]
  rw [modeOmegaSq_half D]

def EvMassFromScaleBridge : Prop := False

theorem no_ev_mass_from_scale_bridge : ¬ EvMassFromScaleBridge := by
  intro h
  exact h

end ProjectionPhysics.MassScaleBridge
