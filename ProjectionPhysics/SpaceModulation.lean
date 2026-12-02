import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import ProjectionPhysics.Explorations.SpaceField3D

noncomputable section
open scoped BigOperators
namespace ProjectionPhysics.SpaceModulation

def fmPhase (m : ℕ → Fin 2) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (m j : ℝ)

lemma fmPhase_succ (m : ℕ → Fin 2) (k : ℕ) :
    fmPhase m (k + 1) = fmPhase m k + (m k : ℝ) := by
  unfold fmPhase
  rw [Finset.sum_range_succ]

def fmCarrier (ω₀ : ℝ) (m : ℕ → Fin 2) (k : ℕ) : ℂ :=
  Complex.exp (Complex.I * (ω₀ * (k : ℝ) + fmPhase m k))

def fmStep (ω₀ : ℝ) (m : ℕ → Fin 2) (k : ℕ) : ℂ :=
  fmCarrier ω₀ m (k + 1) * star (fmCarrier ω₀ m k)

def fmDecodeBit (ω₀ : ℝ) (x : ℂ) : Fin 2 :=
  if x = Complex.exp (Complex.I * (ω₀ : ℂ)) then 0 else 1

lemma fm1_step_phase (ω₀ : ℝ) (m : ℕ → Fin 2) (k : ℕ) :
    fmStep ω₀ m k = Complex.exp (Complex.I * (ω₀ + (m k : ℝ))) := by
  unfold fmStep fmCarrier
  rw [fmPhase_succ]
  norm_num
  have harg : Complex.I * ((ω₀ : ℂ) * ((k : ℂ) + 1) + ((fmPhase m k : ℂ) + ((m k : Fin 2) : ℂ))) =
      Complex.I * ((ω₀ : ℂ) * (k : ℂ) + (fmPhase m k : ℂ)) +
        Complex.I * ((ω₀ : ℂ) + ((m k : Fin 2) : ℂ)) := by
    ring
  rw [harg]
  rw [Complex.exp_add]
  rw [← Complex.exp_conj]
  simp [Complex.conj_I, Complex.conj_ofReal]
  have hp : Complex.exp (Complex.I * ((ω₀ : ℂ) * (k : ℂ) + (fmPhase m k : ℂ))) *
      Complex.exp (-(Complex.I * ((ω₀ : ℂ) * (k : ℂ) + (fmPhase m k : ℂ)))) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    simp
  calc
    Complex.exp (Complex.I * ((ω₀ : ℂ) * (k : ℂ) + (fmPhase m k : ℂ))) *
        Complex.exp (Complex.I * ((ω₀ : ℂ) + ((m k : Fin 2) : ℂ))) *
        Complex.exp (-(Complex.I * ((ω₀ : ℂ) * (k : ℂ) + (fmPhase m k : ℂ))))
        = Complex.exp (Complex.I * ((ω₀ : ℂ) * (k : ℂ) + (fmPhase m k : ℂ))) *
          Complex.exp (-(Complex.I * ((ω₀ : ℂ) * (k : ℂ) + (fmPhase m k : ℂ)))) *
          Complex.exp (Complex.I * ((ω₀ : ℂ) + ((m k : Fin 2) : ℂ))) := by ring
    _ = 1 * Complex.exp (Complex.I * ((ω₀ : ℂ) + ((m k : Fin 2) : ℂ))) := by rw [hp]
    _ = Complex.exp (Complex.I * ((ω₀ : ℂ) + ((m k : Fin 2) : ℂ))) := by simp

private lemma two_pi_int_abs_ne_one {n : ℤ}
    (h : |(2 : ℝ) * Real.pi * (n : ℝ)| = 1) : False := by
  have hnzR : (n : ℝ) ≠ 0 := by
    intro hn0
    have h' : |(2 : ℝ) * Real.pi * (n : ℝ)| = 1 := h
    simp [hn0] at h'
  have hnab : (1 : ℝ) ≤ |(n : ℝ)| := by
    by_contra hlt
    have hlt' : |(n : ℝ)| < 1 := lt_of_not_ge hlt
    have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt')
    exact hnzR (by exact_mod_cast hn0)
  have hbig : (2 : ℝ) * Real.pi * |(n : ℝ)| ≥ 2 * Real.pi := by
    nlinarith [Real.pi_pos, hnab]
  have hrew : |(2 : ℝ) * Real.pi * (n : ℝ)| = 2 * Real.pi * |(n : ℝ)| := by
    rw [abs_mul, abs_mul]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  have h1eq : (2 : ℝ) * Real.pi * |(n : ℝ)| = 1 := by
    rw [← hrew, h]
  nlinarith [hbig, h1eq, Real.pi_gt_three]

lemma fm2_step_readout_injective (ω₀ : ℝ) (b₁ b₂ : Fin 2)
    (h : Complex.exp (Complex.I * (ω₀ + (b₁ : ℝ))) =
         Complex.exp (Complex.I * (ω₀ + (b₂ : ℝ)))) :
    b₁ = b₂ := by
  rcases Complex.exp_eq_exp_iff_exists_int.mp h with ⟨n, hn⟩
  have hsub : Complex.I * ((b₁ : ℝ) - (b₂ : ℝ)) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      Complex.I * ((b₁ : ℝ) - (b₂ : ℝ))
          = Complex.I * (ω₀ + (b₁ : ℝ)) - Complex.I * (ω₀ + (b₂ : ℝ)) := by
            ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := by
            rw [hn]
            ring
  have him := congrArg Complex.im hsub
  have hlin : (b₁ : ℝ) - (b₂ : ℝ) = 2 * Real.pi * (n : ℝ) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using him
  fin_cases b₁ <;> fin_cases b₂
  · rfl
  ·
    exfalso
    norm_num at hlin
    have hlin' : (2 : ℝ) * Real.pi * (n : ℝ) = -1 := by linarith
    have habs : |(2 : ℝ) * Real.pi * (n : ℝ)| = 1 := by
      rw [hlin']
      norm_num
    exact two_pi_int_abs_ne_one habs
  ·
    exfalso
    norm_num at hlin
    have hlin' : (2 : ℝ) * Real.pi * (n : ℝ) = 1 := by linarith
    have habs : |(2 : ℝ) * Real.pi * (n : ℝ)| = 1 := by
      rw [hlin']
      norm_num
    exact two_pi_int_abs_ne_one habs
  · rfl

lemma fm2_message_injective (ω₀ : ℝ) (m m' : ℕ → Fin 2) (T : ℕ)
    (h : ∀ k : Fin (T + 1), fmCarrier ω₀ m k = fmCarrier ω₀ m' k) :
    ∀ j : Fin T, m (j : ℕ) = m' (j : ℕ) := by
  intro j
  have hstep : fmStep ω₀ m (j : ℕ) = fmStep ω₀ m' (j : ℕ) := by
    unfold fmStep
    rw [h ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩, h ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩]
  rw [fm1_step_phase, fm1_step_phase] at hstep
  exact fm2_step_readout_injective ω₀ (m (j : ℕ)) (m' (j : ℕ)) hstep

lemma fm3_decode_roundtrip (ω₀ : ℝ) (m : ℕ → Fin 2) (k : ℕ) :
    fmDecodeBit ω₀ (fmStep ω₀ m k) = m k := by
  by_cases h0 : m k = 0
  · rw [fm1_step_phase, h0]
    unfold fmDecodeBit
    simp
  · have h1 : m k = 1 := by
      by_contra h1n
      have hcases : (m k : ℕ) = 0 ∨ (m k : ℕ) = 1 := by
        have hlt : (m k : ℕ) < 2 := (m k).isLt
        omega
      rcases hcases with h0v | h1v
      · exact h0 (Fin.ext h0v)
      · exact h1n (Fin.ext h1v)
    have hstep1 : fmStep ω₀ m k = Complex.exp (Complex.I * (ω₀ + ((1 : Fin 2) : ℝ))) := by
      rw [fm1_step_phase, h1]
    by_cases hc : fmStep ω₀ m k = Complex.exp (Complex.I * (ω₀ : ℂ))
    ·
      exfalso
      have hc1 : Complex.exp (Complex.I * (ω₀ + ((1 : Fin 2) : ℝ))) =
          Complex.exp (Complex.I * (ω₀ + ((0 : Fin 2) : ℝ))) := by
        simpa using (Eq.trans hstep1.symm hc)
      exact (by norm_num : ¬(1 : Fin 2) = (0 : Fin 2))
        (fm2_step_readout_injective ω₀ 1 0 hc1)
    ·
      have hc' : Complex.exp (Complex.I * (ω₀ + ((1 : Fin 2) : ℝ))) ≠
          Complex.exp (Complex.I * (ω₀ : ℂ)) := by
        intro h
        rw [← hstep1] at h
        exact hc h
      unfold fmDecodeBit
      rw [fm1_step_phase, h1, ite_eq_right hc']

lemma fm4_momentum_responds (m Ĉ₁ Ĉ₂ v0 : ℂ) (hm : m ≠ 0) (hC : Ĉ₁ ≠ Ĉ₂) :
    m * (Ĉ₁ - v0) ≠ m * (Ĉ₂ - v0) := by
  intro h
  apply hC
  have h' : m * (Ĉ₁ - Ĉ₂) = 0 := by
    calc
      m * (Ĉ₁ - Ĉ₂) = m * (Ĉ₁ - v0) - m * (Ĉ₂ - v0) := by
        ring
      _ = 0 := by
        rw [h]
        ring
  exact sub_eq_zero.mp (by
    rcases mul_eq_zero.mp h' with hm0 | hX0
    · exact False.elim (hm hm0)
    · exact hX0)

lemma fm5_direction_modulation_force (m dC C v : ℂ) :
    (0 : ℂ) * C + m * dC - ((0 : ℂ) * v + m * 0) = m * dC := by
  ring

lemma fm6_carrier_unit (ω₀ : ℝ) (m : ℕ → Fin 2) (k : ℕ) :
    Complex.normSq (fmCarrier ω₀ m k) = 1 := by
  unfold fmCarrier
  rw [Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
  have hre : (Complex.I * (ω₀ * (k : ℝ) + fmPhase m k)).re = 0 := by simp
  have him : (Complex.I * (ω₀ * (k : ℝ) + fmPhase m k)).im =
      ω₀ * (k : ℝ) + fmPhase m k := by simp
  rw [hre, him]
  simp [Real.exp_zero]
  rw [← Real.sin_sq_add_cos_sq (ω₀ * (k : ℝ) + fmPhase m k)]
  ring

def rotFlow (Ω : ℝ) : SpaceField3D.VecField4 :=
  { x := fun _ _ j _ => -Ω * (j : ℝ)
    , y := fun _ i _ _ => Ω * (i : ℝ)
    , z := fun _ _ _ _ => 0 }

lemma fm8_rot_flow_curl_z (Ω : ℝ) (t i j k : ℤ) :
    SpaceField3D.CurlZ (rotFlow Ω) t i j k = 2 * Ω := by
  unfold SpaceField3D.CurlZ SpaceField3D.Dx SpaceField3D.Dy rotFlow
  push_cast
  ring

lemma fm8b_rot_flow_curl_xy (Ω : ℝ) (t i j k : ℤ) :
    SpaceField3D.CurlX (rotFlow Ω) t i j k = 0 ∧
    SpaceField3D.CurlY (rotFlow Ω) t i j k = 0 := by
  unfold SpaceField3D.CurlX SpaceField3D.CurlY SpaceField3D.Dx SpaceField3D.Dy
    SpaceField3D.Dz rotFlow
  constructor <;> push_cast <;> ring

lemma fm9_intrinsic_frequency (Ω : ℝ) (t i j k : ℤ) :
    Ω = SpaceField3D.CurlZ (rotFlow Ω) t i j k / 2 := by
  rw [fm8_rot_flow_curl_z]
  ring

lemma fm10_frequency_from_B (Ω : ℝ) (t i j k : ℤ) :
    Ω = (SpaceField3D.B_of (rotFlow Ω)).z t i j k / 2 := by
  unfold SpaceField3D.B_of
  change Ω = SpaceField3D.CurlZ (rotFlow Ω) t i j k / 2
  rw [fm8_rot_flow_curl_z]
  ring

lemma fm11_carrier_on_intrinsic (Ω : ℝ) (m : ℕ → Fin 2) (k : ℕ) :
    fmStep Ω m k = Complex.exp (Complex.I * (Ω + (m k : ℝ))) := by
  exact fm1_step_phase Ω m k

lemma fm12_positive_frequency (Ω : ℝ) (m : ℕ → Fin 2) (k : ℕ) (hΩ : 0 < Ω) :
    0 < Ω + (m k : ℝ) := by
  have hm : (0 : ℝ) ≤ (m k : ℝ) := by
    have hlt : (m k : ℕ) < 2 := (m k).isLt
    have hcases : (m k : ℕ) = 0 ∨ (m k : ℕ) = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num
  linarith

end ProjectionPhysics.SpaceModulation
