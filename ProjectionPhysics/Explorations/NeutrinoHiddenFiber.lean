import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import ProjectionPhysics.Explorations.MaxwellSpace
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.NeutrinoHiddenFiber

open ProjectionPhysics
open ProjectionPhysics.VibrationStatistics

@[ext]
structure Excitation where
  divergence : ℤ
  hiddenPhase : ℝ → ℂ

noncomputable def electron : Excitation :=
  { divergence := -1, hiddenPhase := fullAngleHelix }

noncomputable def positron : Excitation :=
  { divergence := 1, hiddenPhase := fullAngleHelix }

noncomputable def photonLike : Excitation :=
  { divergence := 0, hiddenPhase := fullAngleHelix }

noncomputable def neutrinoLike : Excitation :=
  { divergence := 0, hiddenPhase := halfAngleHelix }

def reverseCharge (e : Excitation) : Excitation :=
  { e with divergence := -e.divergence }

@[simp] theorem reverseCharge_divergence (e : Excitation) :
    (reverseCharge e).divergence = -e.divergence := rfl

@[simp] theorem reverseCharge_phase (e : Excitation) :
    (reverseCharge e).hiddenPhase = e.hiddenPhase := rfl

theorem reverseCharge_involutive (e : Excitation) :
    reverseCharge (reverseCharge e) = e := by
  ext <;> simp [reverseCharge]

theorem reverseCharge_electron : reverseCharge electron = positron := by
  ext <;> simp [electron, positron, reverseCharge]

theorem reverseCharge_positron : reverseCharge positron = electron := by
  ext <;> simp [electron, positron, reverseCharge]

theorem electron_positron_net_charge_zero :
    electron.divergence + positron.divergence = 0 := by
  norm_num [electron, positron]

theorem electron_divergence : electron.divergence = -1 := rfl
theorem positron_divergence : positron.divergence = 1 := rfl
theorem electron_reverse_is_positron_divergence :
    (reverseCharge electron).divergence = positron.divergence := by
  norm_num [electron, positron, reverseCharge]

def IsNeutral (e : Excitation) : Prop := e.divergence = 0

theorem neutral_reverse_divergence_fixed {e : Excitation} (h : IsNeutral e) :
    (reverseCharge e).divergence = e.divergence := by
  simp [reverseCharge, IsNeutral] at h ⊢
  rw [h]
  norm_num

theorem neutrinoLike_neutral : IsNeutral neutrinoLike := rfl
theorem photonLike_neutral : IsNeutral photonLike := rfl
theorem electron_not_neutral : ¬ IsNeutral electron := by
  norm_num [IsNeutral, electron]

theorem reverseCharge_of_neutral_eq_self {e : Excitation} (h : IsNeutral e) :
    reverseCharge e = e := by
  ext
  · exact neutral_reverse_divergence_fixed h
  · simp [reverseCharge]

theorem reverseCharge_neutrinoLike : reverseCharge neutrinoLike = neutrinoLike := by
  exact reverseCharge_of_neutral_eq_self neutrinoLike_neutral

theorem reverseCharge_photonLike : reverseCharge photonLike = photonLike := by
  exact reverseCharge_of_neutral_eq_self photonLike_neutral

theorem reverseCharge_preserves_bosonic {e : Excitation} (h : IsBosonicF e.hiddenPhase) :
    IsBosonicF (reverseCharge e).hiddenPhase := by
  simpa [reverseCharge] using h

theorem reverseCharge_preserves_fermionic {e : Excitation} (h : IsFermionicF e.hiddenPhase) :
    IsFermionicF (reverseCharge e).hiddenPhase := by
  simpa [reverseCharge] using h

def PhotonKinematics (C : SpaceField) : Prop :=
  ∀ t x : ℤ, Dt (B_of C) t x = -Dx (E_of C) t x

theorem photon_kinematics_automatic (C : SpaceField) : PhotonKinematics C := by
  intro t x
  exact faraday_automatic C t x

def PhotonWave (C : SpaceField) (c : ℝ) : Prop :=
  ∀ t x : ℤ, Dt (Dt C) t x = c ^ 2 * Dx (Dx C) t x

theorem ampere_iff_photon_wave_at (C : SpaceField) (c : ℝ) (t x : ℤ) :
    Dt (E_of C) t x = -c ^ 2 * Dx (B_of C) t x ↔
    Dt (Dt C) t x = c ^ 2 * Dx (Dx C) t x := by
  exact ampere_iff_wave_equation C c t x

theorem photonLike_bosonic_phase : IsBosonicF photonLike.hiddenPhase := by
  simpa [photonLike] using fullAngleHelix_bosonic

theorem photonLike_closure_defect_zero (θ : ℝ) :
    ClosureDefect photonLike.hiddenPhase 1 θ = 0 := by
  change fullAngleHelix (θ + 2 * Real.pi) - (1 : ℂ) * fullAngleHelix θ = 0
  rw [fullAngleHelix_bosonic θ]
  ring

def IsNeutrinoLike (e : Excitation) : Prop :=
  IsNeutral e ∧ IsFermionicF e.hiddenPhase

theorem neutrinoLike_is_neutrino_like : IsNeutrinoLike neutrinoLike := by
  constructor
  · exact neutrinoLike_neutral
  · simpa [neutrinoLike] using halfAngleHelix_fermionic

theorem neutrinoLike_four_pi : ∀ θ : ℝ,
    neutrinoLike.hiddenPhase (θ + 4 * Real.pi) = neutrinoLike.hiddenPhase θ := by
  simpa [neutrinoLike] using fermionic_four_pi halfAngleHelix halfAngleHelix_fermionic

theorem neutrinoLike_closure_defect_zero (θ : ℝ) :
    ClosureDefect neutrinoLike.hiddenPhase (-1) θ = 0 := by
  change halfAngleHelix (θ + 2 * Real.pi) - (-1 : ℂ) * halfAngleHelix θ = 0
  rw [halfAngleHelix_fermionic θ]
  ring

theorem neutrinoLike_not_bosonic : ¬ IsBosonicF neutrinoLike.hiddenPhase := by
  intro hb
  have hf : IsFermionicF neutrinoLike.hiddenPhase := by
    simpa [neutrinoLike] using halfAngleHelix_fermionic
  have hzero := not_bosonic_and_fermionic neutrinoLike.hiddenPhase hb hf
  have hhalf : neutrinoLike.hiddenPhase 0 = 0 := hzero 0
  have hone : neutrinoLike.hiddenPhase 0 = (1 : ℂ) := by
    apply Complex.ext <;> norm_num [neutrinoLike, halfAngleHelix]
  rw [hone] at hhalf
  norm_num at hhalf

theorem isNeutrinoLike_reverse_iff (e : Excitation) :
    IsNeutrinoLike (reverseCharge e) ↔ IsNeutrinoLike e := by
  constructor
  · intro h
    constructor
    · have hz : -e.divergence = 0 := by
        simpa [IsNeutral, reverseCharge] using h.1
      have hz' : e.divergence = 0 := neg_eq_zero.mp hz
      exact hz'
    · simpa [reverseCharge] using h.2
  · intro h
    constructor
    · have hz : e.divergence = 0 := h.1
      simp [IsNeutral, reverseCharge, hz]
    · simpa [reverseCharge] using h.2

theorem photonLike_not_neutrinoLike : ¬ IsNeutrinoLike photonLike := by
  intro h
  have hb : IsBosonicF photonLike.hiddenPhase := photonLike_bosonic_phase
  have hf : IsFermionicF photonLike.hiddenPhase := h.2
  have hzero := not_bosonic_and_fermionic photonLike.hiddenPhase hb hf
  have hhalf : photonLike.hiddenPhase 0 = 0 := hzero 0
  have hone : photonLike.hiddenPhase 0 = (1 : ℂ) := by
    apply Complex.ext <;> norm_num [photonLike, fullAngleHelix]
  rw [hone] at hhalf
  norm_num at hhalf

noncomputable def conjugatePhase (f : ℝ → ℂ) : ℝ → ℂ :=
  fun θ => star (f θ)

theorem fermionic_conjugate (f : ℝ → ℂ) (h : IsFermionicF f) :
    IsFermionicF (conjugatePhase f) := by
  intro θ
  change star (f (θ + 2 * Real.pi)) = (-1 : ℂ) * star (f θ)
  rw [h θ]
  simp

noncomputable def neutrinoLeft : Excitation := neutrinoLike

noncomputable def neutrinoRight : Excitation :=
  { divergence := 0, hiddenPhase := conjugatePhase halfAngleHelix }

theorem neutrinoLeft_neutral : IsNeutral neutrinoLeft := by
  simpa [neutrinoLeft] using neutrinoLike_neutral

theorem neutrinoRight_neutral : IsNeutral neutrinoRight := rfl

theorem neutrinoLeft_fermionic : IsFermionicF neutrinoLeft.hiddenPhase := by
  simpa [neutrinoLeft, neutrinoLike] using halfAngleHelix_fermionic

theorem neutrinoRight_fermionic : IsFermionicF neutrinoRight.hiddenPhase := by
  simpa [neutrinoRight] using fermionic_conjugate halfAngleHelix halfAngleHelix_fermionic

theorem neutrinoLeft_is_neutrino_like : IsNeutrinoLike neutrinoLeft := by
  constructor
  · exact neutrinoLeft_neutral
  · exact neutrinoLeft_fermionic

theorem neutrinoRight_is_neutrino_like : IsNeutrinoLike neutrinoRight := by
  constructor
  · exact neutrinoRight_neutral
  · exact neutrinoRight_fermionic

theorem neutrinoLeft_right_same_charge :
    neutrinoLeft.divergence = neutrinoRight.divergence := by
  norm_num [neutrinoLeft, neutrinoRight, neutrinoLike]

theorem reverseCharge_neutrinoLeft : reverseCharge neutrinoLeft = neutrinoLeft := by
  exact reverseCharge_of_neutral_eq_self neutrinoLeft_neutral

theorem reverseCharge_neutrinoRight : reverseCharge neutrinoRight = neutrinoRight := by
  exact reverseCharge_of_neutral_eq_self neutrinoRight_neutral

def WeakChiralityInputProvided : Prop := False

theorem weak_chirality_not_provided : ¬ WeakChiralityInputProvided := by
  intro h
  exact h

end ProjectionPhysics.NeutrinoHiddenFiber
