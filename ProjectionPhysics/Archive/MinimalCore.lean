import ProjectionPhysics.Archive.Clifford
import ProjectionPhysics.Archive.HiddenOnlyHiggs
import ProjectionPhysics.Explorations.GlueballBridge

namespace ProjectionPhysics

instance : Zero Spinor := ⟨⟨0, 0⟩⟩

def spinFlow (σ : Mat2) (ψ : Spinor) : Spinor :=
  matMulSpinor σ ψ

def componentNorm (z : ℂ) : Nat :=
  Int.natAbs z.re + Int.natAbs z.im

def spinFlowAnchorMass (σ : Mat2) (ψ : Spinor) : Nat :=
  componentNorm (spinFlow σ ψ).ψ₁ + componentNorm (spinFlow σ ψ).ψ₂

theorem complex_nonzero_has_component (z : ℂ) (hz : z ≠ 0) :
    z.re ≠ 0 ∨ z.im ≠ 0 := by
  by_cases hr : z.re = 0
  · by_cases hi : z.im = 0
    · exfalso
      apply hz
      apply ℂ.ext
      · exact hr
      · exact hi
    · exact Or.inr hi
  · exact Or.inl hr

theorem componentNorm_pos_of_nonzero (z : ℂ) (hz : z ≠ 0) :
    0 < componentNorm z := by
  rcases complex_nonzero_has_component z hz with hr | hi
  · have hnr : Int.natAbs z.re ≠ 0 := Int.natAbs_ne_zero.mpr hr
    have hpos : 0 < Int.natAbs z.re := Nat.pos_of_ne_zero hnr
    unfold componentNorm
    omega
  · have hni : Int.natAbs z.im ≠ 0 := Int.natAbs_ne_zero.mpr hi
    have hpos : 0 < Int.natAbs z.im := Nat.pos_of_ne_zero hni
    unfold componentNorm
    omega

theorem spinor_nonzero_has_component (s : Spinor) (hs : s ≠ 0) :
    s.ψ₁ ≠ 0 ∨ s.ψ₂ ≠ 0 := by
  by_cases h1 : s.ψ₁ = 0
  · by_cases h2 : s.ψ₂ = 0
    · exfalso
      apply hs
      apply Spinor.ext
      · exact h1
      · exact h2
    · exact Or.inr h2
  · exact Or.inl h1

theorem matMulSpinor_zero (M : Mat2) : matMulSpinor M 0 = 0 := by
  change matMulSpinor M (⟨0, 0⟩ : Spinor) = (⟨0, 0⟩ : Spinor)
  apply Spinor.ext <;> apply ℂ.ext <;>
    simp [matMulSpinor, ℂ.mul_re, ℂ.mul_im,
      ℂ.ofNat0_re, ℂ.ofNat0_im] <;> omega

theorem spin_flow_sigma1_nonzero_of_spinor_nonzero
    (ψ : Spinor) (hψ : ψ ≠ 0) :
    spinFlow σ₁ ψ ≠ 0 := by
  intro h0
  apply hψ

  have hinv : matMulSpinor σ₁ (matMulSpinor σ₁ ψ) = ψ := by
    rw [← spinor_rep_hom σ₁ σ₁ ψ, sigma1_sq]
    apply Spinor.ext <;> apply ℂ.ext <;>
      simp [matMulSpinor, ℂ.mul_re, ℂ.mul_im,
        ℂ.ofNat1_re, ℂ.ofNat1_im] <;> omega
  have h0' : matMulSpinor σ₁ ψ = 0 := by
    simpa [spinFlow] using h0
  rw [← hinv]
  rw [h0']
  exact matMulSpinor_zero σ₁

theorem spin_flow_anchor_mass_pos_of_spinor_nonzero
    (ψ : Spinor) (hψ : ψ ≠ 0) :
    0 < spinFlowAnchorMass σ₁ ψ := by
  have hsf : spinFlow σ₁ ψ ≠ 0 := spin_flow_sigma1_nonzero_of_spinor_nonzero ψ hψ
  have hcomp : (spinFlow σ₁ ψ).ψ₁ ≠ 0 ∨ (spinFlow σ₁ ψ).ψ₂ ≠ 0 :=
    spinor_nonzero_has_component (spinFlow σ₁ ψ) hsf
  unfold spinFlowAnchorMass
  rcases hcomp with h1 | h2
  · have hp := componentNorm_pos_of_nonzero (spinFlow σ₁ ψ).ψ₁ h1
    omega
  · have hp := componentNorm_pos_of_nonzero (spinFlow σ₁ ψ).ψ₂ h2
    omega

theorem spin_flow_anchor_mass_zero_of_zero_spinor :
    spinFlowAnchorMass σ₁ (⟨0, 0⟩ : Spinor) = 0 := by
  unfold spinFlowAnchorMass spinFlow componentNorm
  simp [matMulSpinor, σ₁, ℂ.mul_re, ℂ.mul_im,
    ℂ.ofNat0_re, ℂ.ofNat0_im, ℂ.ofNat1_re, ℂ.ofNat1_im]

def hiddenSpinAnchorMassSquared (h : PureHiddenNumber) : Int :=
  h.value * h.value

theorem hidden_spin_anchor_mass_squared_nonzero
    (h : PureHiddenNumber) (hh : h.value ≠ 0) :
    hiddenSpinAnchorMassSquared h ≠ 0 := by
  change h.value * h.value ≠ 0
  exact Int.mul_ne_zero hh hh

theorem hidden_spin_anchor_mass_squared_zero_of_zero :
    hiddenSpinAnchorMassSquared ⟨0⟩ = 0 := by
  rfl

def minimalTripletGlueball (a b c : PureHiddenNumber) : Glueball :=
  tripletScalarGlueball a b c

theorem minimal_triplet_glueball_is_singlet (a b c : PureHiddenNumber) :
    ColorSinglet (minimalTripletGlueball a b c).configuration.colorProfile := by
  simpa [minimalTripletGlueball] using triplet_scalar_glueball_is_singlet a b c

theorem triplet_glueball_mass_squared_formula (a b c : PureHiddenNumber) :
    pureGlueMassSquared (minimalTripletGlueball a b c) =
      Int.ofNat (Int.natAbs a.value * Int.natAbs a.value +
                 Int.natAbs b.value * Int.natAbs b.value +
                 Int.natAbs c.value * Int.natAbs c.value) := by
  simp [minimalTripletGlueball, pureGlueMassSquared, tripletScalarGlueball,
    configurationFieldEnergy, gluonModeEnergy]
  ac_rfl

theorem triplet_glueball_mass_squared_positive_of_any_nonzero
    (a b c : PureHiddenNumber)
    (h : a.value ≠ 0 ∨ b.value ≠ 0 ∨ c.value ≠ 0) :
    0 < pureGlueMassSquared (minimalTripletGlueball a b c) := by
  have hnz : pureGlueMassSquared (minimalTripletGlueball a b c) ≠ 0 := by
    rcases h with ha | hb | hc
    · exact pure_glue_mass_squared_nonzero_of_nonzero_mode
        (minimalTripletGlueball a b c) ⟨a, .c0⟩
          (by simp [minimalTripletGlueball, tripletScalarGlueball]) ha
    · exact pure_glue_mass_squared_nonzero_of_nonzero_mode
        (minimalTripletGlueball a b c) ⟨b, .c1⟩
          (by simp [minimalTripletGlueball, tripletScalarGlueball]) hb
    · exact pure_glue_mass_squared_nonzero_of_nonzero_mode
        (minimalTripletGlueball a b c) ⟨c, .c2⟩
          (by simp [minimalTripletGlueball, tripletScalarGlueball]) hc
  have hnneg : 0 ≤ pureGlueMassSquared (minimalTripletGlueball a b c) :=
    pure_glue_mass_squared_is_nonnegative (minimalTripletGlueball a b c)
  omega

theorem triplet_unit_mode_mass_squared_is_three :
    pureGlueMassSquared (minimalTripletGlueball ⟨1⟩ ⟨1⟩ ⟨1⟩) = 3 := by
  rw [triplet_glueball_mass_squared_formula]
  native_decide

theorem triplet_unit_mode_mass_squared_positive :
    0 < pureGlueMassSquared (minimalTripletGlueball ⟨1⟩ ⟨1⟩ ⟨1⟩) := by
  rw [triplet_unit_mode_mass_squared_is_three]
  native_decide

end ProjectionPhysics
