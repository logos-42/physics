import ProjectionPhysics.Explorations.NeutralHiddenOscillation

namespace ProjectionPhysics.WeakVertexBoundary

open ProjectionPhysics
open ProjectionPhysics.NeutralHiddenOscillation

variable {n : ℕ} [NeZero n]

inductive Chirality where
  | left
  | right
  deriving DecidableEq

namespace Chirality

def opposite : Chirality → Chirality
  | left => right
  | right => left

@[simp] theorem opposite_left : opposite left = right := rfl
@[simp] theorem opposite_right : opposite right = left := rfl

theorem opposite_involutive (c : Chirality) : opposite (opposite c) = c := by
  cases c <;> rfl

end Chirality

abbrev WeakVertexRule (n : ℕ) [NeZero n] := HiddenNeutrino n → Chirality

noncomputable def leptonSign (N : HiddenNeutrino n) : ℤ :=
  orientationSign (circulation N.hidden)

theorem anti_leptonSign (N : HiddenNeutrino n) :
    leptonSign (antiHiddenNeutrino N) = -leptonSign N := by
  unfold leptonSign
  exact anti_hidden_lepton_sign N

theorem orientationSign_eq_one_or_neg_one {x : ℝ} (hx : x ≠ 0) :
    orientationSign x = 1 ∨ orientationSign x = -1 := by
  by_cases hpos : x > 0
  · left
    simp [orientationSign, hpos]
  · right
    have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hx
    simp [orientationSign, hpos, hxneg]

theorem leptonSign_eq_one_or_neg_one (N : HiddenNeutrino n) :
    leptonSign N = 1 ∨ leptonSign N = -1 := by
  unfold leptonSign
  exact orientationSign_eq_one_or_neg_one N.circulation_nonzero

def MapsPositiveToLeft (R : WeakVertexRule n) : Prop :=
  ∀ N, leptonSign N = 1 → R N = Chirality.left

def MapsNegativeToRight (R : WeakVertexRule n) : Prop :=
  ∀ N, leptonSign N = -1 → R N = Chirality.right

def MapsPositiveToRight (R : WeakVertexRule n) : Prop :=
  ∀ N, leptonSign N = 1 → R N = Chirality.right

def MapsNegativeToLeft (R : WeakVertexRule n) : Prop :=
  ∀ N, leptonSign N = -1 → R N = Chirality.left

theorem anti_rule_opposite_of_left_right
    (R : WeakVertexRule n)
    (hpos : MapsPositiveToLeft R)
    (hneg : MapsNegativeToRight R)
    (N : HiddenNeutrino n) :
    R (antiHiddenNeutrino N) = Chirality.opposite (R N) := by
  rcases leptonSign_eq_one_or_neg_one N with hN | hN
  · have hanti : leptonSign (antiHiddenNeutrino N) = -1 := by
      rw [anti_leptonSign N, hN]
    rw [hneg _ hanti, hpos _ hN]
    rfl
  · have hanti : leptonSign (antiHiddenNeutrino N) = 1 := by
      rw [anti_leptonSign N, hN]
      norm_num
    rw [hpos _ hanti, hneg _ hN]
    rfl

theorem anti_rule_opposite_of_right_left
    (R : WeakVertexRule n)
    (hpos : MapsPositiveToRight R)
    (hneg : MapsNegativeToLeft R)
    (N : HiddenNeutrino n) :
    R (antiHiddenNeutrino N) = Chirality.opposite (R N) := by
  rcases leptonSign_eq_one_or_neg_one N with hN | hN
  · have hanti : leptonSign (antiHiddenNeutrino N) = -1 := by
      rw [anti_leptonSign N, hN]
    rw [hneg _ hanti, hpos _ hN]
    rfl
  · have hanti : leptonSign (antiHiddenNeutrino N) = 1 := by
      rw [anti_leptonSign N, hN]
      norm_num
    rw [hpos _ hanti, hneg _ hN]
    rfl

def AntiOpposite (R : WeakVertexRule n) : Prop :=
  ∀ N, R (antiHiddenNeutrino N) = Chirality.opposite (R N)

noncomputable def leftPositiveRule : WeakVertexRule n :=
  fun N => if leptonSign N = 1 then Chirality.left else Chirality.right

noncomputable def rightPositiveRule : WeakVertexRule n :=
  fun N => if leptonSign N = 1 then Chirality.right else Chirality.left

theorem leftPositiveRule_of_pos (N : HiddenNeutrino n) (h : leptonSign N = 1) :
    leftPositiveRule N = Chirality.left := by
  simp [leftPositiveRule, h]

theorem leftPositiveRule_of_neg (N : HiddenNeutrino n) (h : leptonSign N = -1) :
    leftPositiveRule N = Chirality.right := by
  simp [leftPositiveRule, h]

theorem rightPositiveRule_of_pos (N : HiddenNeutrino n) (h : leptonSign N = 1) :
    rightPositiveRule N = Chirality.right := by
  simp [rightPositiveRule, h]

theorem rightPositiveRule_of_neg (N : HiddenNeutrino n) (h : leptonSign N = -1) :
    rightPositiveRule N = Chirality.left := by
  simp [rightPositiveRule, h]

theorem leftPositiveRule_anti_opposite : AntiOpposite (leftPositiveRule (n := n)) := by
  intro N
  exact anti_rule_opposite_of_left_right
    leftPositiveRule leftPositiveRule_of_pos leftPositiveRule_of_neg N

theorem rightPositiveRule_anti_opposite : AntiOpposite (rightPositiveRule (n := n)) := by
  intro N
  exact anti_rule_opposite_of_right_left
    rightPositiveRule rightPositiveRule_of_pos rightPositiveRule_of_neg N

theorem leptonSign_unitHiddenNeutrino :
    leptonSign (unitHiddenNeutrino (n := n)) = 1 := by
  unfold leptonSign unitHiddenNeutrino
  rw [circulation_constant n 1]
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (NeZero.pos n)
  simp [orientationSign, hnpos]

theorem leftPositiveRule_ne_rightPositiveRule_at_unit :
    leftPositiveRule (unitHiddenNeutrino (n := n)) ≠
      rightPositiveRule (unitHiddenNeutrino (n := n)) := by
  rw [leftPositiveRule_of_pos _ leptonSign_unitHiddenNeutrino,
      rightPositiveRule_of_pos _ leptonSign_unitHiddenNeutrino]
  intro h
  cases h

theorem orientation_flip_does_not_determine_initial_chirality :
    ¬ (∀ R : WeakVertexRule n, AntiOpposite R →
        R = leftPositiveRule (n := n)) := by
  intro h
  have heq := h (rightPositiveRule (n := n)) rightPositiveRule_anti_opposite
  have hpoint :
      rightPositiveRule (unitHiddenNeutrino (n := n)) =
        leftPositiveRule (unitHiddenNeutrino (n := n)) :=
    congrFun heq (unitHiddenNeutrino (n := n))
  exact leftPositiveRule_ne_rightPositiveRule_at_unit hpoint.symm

theorem orientation_sign_boundary :
    (∀ N : HiddenNeutrino n, leptonSign (antiHiddenNeutrino N) = -leptonSign N) ∧
    AntiOpposite (leftPositiveRule (n := n)) ∧
    AntiOpposite (rightPositiveRule (n := n)) ∧
    leftPositiveRule (unitHiddenNeutrino (n := n)) ≠
      rightPositiveRule (unitHiddenNeutrino (n := n)) := by
  exact ⟨anti_leptonSign,
    leftPositiveRule_anti_opposite,
    rightPositiveRule_anti_opposite,
    leftPositiveRule_ne_rightPositiveRule_at_unit⟩

def FullWeakInteractionFromWeakVertexBoundary : Prop := False

theorem full_weak_interaction_not_from_weak_vertex_boundary :
    ¬ FullWeakInteractionFromWeakVertexBoundary := by
  intro h
  exact h

end ProjectionPhysics.WeakVertexBoundary
