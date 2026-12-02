import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.MaxwellSpace
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.FlowStateSpace

open ProjectionPhysics
open ProjectionPhysics.VibrationStatistics

@[ext]
structure FlowState where
  C : SpaceField
  hiddenPhase : ℝ → ℂ
  mu : ℝ

def chargeSeed (s : FlowState) (t x : ℤ) : ℝ :=
  Dx s.C t x

def NeutralAt (s : FlowState) (t x : ℤ) : Prop :=
  chargeSeed s t x = 0

def ChargedAt (s : FlowState) (t x : ℤ) (q : ℝ) : Prop :=
  chargeSeed s t x = q

def reverseFlow (s : FlowState) : FlowState :=
  { s with C := fun t x => -s.C t x }

@[simp] theorem reverseFlow_C (s : FlowState) (t x : ℤ) :
    (reverseFlow s).C t x = -s.C t x := rfl

@[simp] theorem reverseFlow_hiddenPhase (s : FlowState) :
    (reverseFlow s).hiddenPhase = s.hiddenPhase := rfl

@[simp] theorem reverseFlow_mu (s : FlowState) :
    (reverseFlow s).mu = s.mu := rfl

theorem reverseFlow_involutive (s : FlowState) :
    reverseFlow (reverseFlow s) = s := by
  ext <;> simp [reverseFlow]

theorem chargeSeed_reverse (s : FlowState) (t x : ℤ) :
    chargeSeed (reverseFlow s) t x = -chargeSeed s t x := by
  unfold chargeSeed reverseFlow Dx
  ring

theorem neutralAt_reverse {s : FlowState} (h : NeutralAt s t x) :
    NeutralAt (reverseFlow s) t x := by
  unfold NeutralAt at h ⊢
  rw [chargeSeed_reverse, h]
  norm_num

def shiftPhase (s : FlowState) (φ : ℝ) : FlowState :=
  { s with hiddenPhase := fun θ => s.hiddenPhase (θ + φ) }

theorem shiftPhase_closure {s : FlowState} {σ : ℂ}
    (h : ClosureFactor s.hiddenPhase σ) (φ : ℝ) :
    ClosureFactor (shiftPhase s φ).hiddenPhase σ := by
  intro θ
  dsimp [shiftPhase]
  convert h (θ + φ) using 2
  ring

theorem shiftPhase_preserves_bosonic {s : FlowState}
    (h : IsBosonicF s.hiddenPhase) (φ : ℝ) :
    IsBosonicF (shiftPhase s φ).hiddenPhase := by
  simpa [IsBosonicF] using shiftPhase_closure h φ

theorem shiftPhase_preserves_fermionic {s : FlowState}
    (h : IsFermionicF s.hiddenPhase) (φ : ℝ) :
    IsFermionicF (shiftPhase s φ).hiddenPhase := by
  simpa [IsFermionicF] using shiftPhase_closure h φ

def updateMu (s : FlowState) (η : ℝ) : FlowState :=
  { s with mu := s.mu + η * (1 - s.mu) }

@[simp] theorem updateMu_mu (s : FlowState) (η : ℝ) :
    (updateMu s η).mu = s.mu + η * (1 - s.mu) := rfl

theorem updateMu_zero (s : FlowState) : (updateMu s 0).mu = s.mu := by
  simp [updateMu]

theorem updateMu_one (s : FlowState) : (updateMu s 1).mu = 1 := by
  simp [updateMu]

def massFactor (s : FlowState) : ℝ := 1 - s.mu

@[simp] theorem massFactor_reverse (s : FlowState) :
    massFactor (reverseFlow s) = massFactor s := by
  simp [massFactor, reverseFlow]

def GloballyNeutral (s : FlowState) : Prop :=
  ∀ t x : ℤ, NeutralAt s t x

def PhotonLikeState (s : FlowState) : Prop :=
  GloballyNeutral s ∧ IsBosonicF s.hiddenPhase

def NeutrinoLikeState (s : FlowState) : Prop :=
  GloballyNeutral s ∧ IsFermionicF s.hiddenPhase

theorem globallyNeutral_reverse {s : FlowState} (h : GloballyNeutral s) :
    GloballyNeutral (reverseFlow s) := by
  intro t x
  exact neutralAt_reverse (h t x)

theorem neutrinoLikeState_reverse_iff (s : FlowState) :
    NeutrinoLikeState (reverseFlow s) ↔ NeutrinoLikeState s := by
  constructor
  · intro h
    constructor
    · intro t x
      have hz := h.1 t x
      unfold NeutralAt at hz ⊢
      rw [chargeSeed_reverse] at hz
      linarith
    · simpa [reverseFlow] using h.2
  · intro h
    constructor
    · exact globallyNeutral_reverse h.1
    · simpa [reverseFlow] using h.2

theorem photonLikeState_reverse_iff (s : FlowState) :
    PhotonLikeState (reverseFlow s) ↔ PhotonLikeState s := by
  constructor
  · intro h
    constructor
    · intro t x
      have hz := h.1 t x
      unfold NeutralAt at hz ⊢
      rw [chargeSeed_reverse] at hz
      linarith
    · simpa [reverseFlow] using h.2
  · intro h
    constructor
    · exact globallyNeutral_reverse h.1
    · simpa [reverseFlow] using h.2

theorem neutrinoLike_not_charged {s : FlowState} (h : NeutrinoLikeState s) :
    ¬ ∃ t x : ℤ, ChargedAt s t x 1 ∨ ChargedAt s t x (-1) := by
  rintro ⟨t, x, hc | hc⟩
  · have hz := h.1 t x
    unfold NeutralAt at hz
    unfold ChargedAt at hc
    linarith
  · have hz := h.1 t x
    unfold NeutralAt at hz
    unfold ChargedAt at hc
    linarith

theorem updateMu_preserves_charge_and_phase (s : FlowState) (η t x θ) :
    chargeSeed (updateMu s η) t x = chargeSeed s t x ∧
    (updateMu s η).hiddenPhase θ = s.hiddenPhase θ := by
  simp [updateMu, chargeSeed]

end ProjectionPhysics.FlowStateSpace
