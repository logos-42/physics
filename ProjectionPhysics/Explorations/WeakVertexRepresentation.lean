import ProjectionPhysics.Explorations.WeakVertexBoundary
import ProjectionPhysics.Explorations.HiddenBundleDefect

namespace ProjectionPhysics.WeakVertexRepresentation

open ProjectionPhysics
open ProjectionPhysics.NeutralHiddenOscillation
open ProjectionPhysics.WeakVertexBoundary
open ProjectionPhysics.HiddenBundleDefect

variable {n : ℕ} [NeZero n]

inductive RepresentationClass where
  | trivial
  | defect
  deriving DecidableEq

namespace RepresentationClass

noncomputable def ofHolonomy (h : EdgePhase) : RepresentationClass :=
  if h = 1 then trivial else defect

@[simp] theorem ofHolonomy_one : ofHolonomy (1 : EdgePhase) = trivial := by
  simp [ofHolonomy]

theorem ofHolonomy_ne_one {h : EdgePhase} (hh : h ≠ 1) : ofHolonomy h = defect := by
  simp [ofHolonomy, hh]

theorem pureGauge_ofHolonomy_trivial (g : Fin 4 → EdgePhase) :
    ofHolonomy (plaquetteHolonomy (pureGaugeEdges g)) = trivial := by
  rw [plaquetteHolonomy_pureGauge_one g]
  exact ofHolonomy_one

theorem oneDefect_ofHolonomy_defect {d : EdgePhase} (hd : d ≠ 1) :
    ofHolonomy (plaquetteHolonomy (oneDefectEdges d)) = defect := by
  rw [plaquetteHolonomy_oneDefect]
  exact ofHolonomy_ne_one hd

end RepresentationClass

abbrev WeakRepresentationRule := RepresentationClass → ℤ → Chirality

def AntiOppositeOnSignsAt (cls : RepresentationClass) (R : WeakRepresentationRule) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = -1 →
    R cls (-s) = Chirality.opposite (R cls s)

def signLeftPositiveRule : WeakRepresentationRule :=
  fun _ s => if s = 1 then Chirality.left else Chirality.right

def signRightPositiveRule : WeakRepresentationRule :=
  fun _ s => if s = 1 then Chirality.right else Chirality.left

theorem signLeftPositiveRule_antiOppositeAt (cls : RepresentationClass) :
    AntiOppositeOnSignsAt cls signLeftPositiveRule := by
  intro s hs
  rcases hs with rfl | rfl <;> simp [signLeftPositiveRule]

theorem signRightPositiveRule_antiOppositeAt (cls : RepresentationClass) :
    AntiOppositeOnSignsAt cls signRightPositiveRule := by
  intro s hs
  rcases hs with rfl | rfl <;> simp [signRightPositiveRule]

theorem trivial_does_not_determine_left :
    ¬ (∀ R : WeakRepresentationRule,
        AntiOppositeOnSignsAt RepresentationClass.trivial R →
        R RepresentationClass.trivial (1 : ℤ) = Chirality.left) := by
  intro h
  have hr := h signRightPositiveRule
    (signRightPositiveRule_antiOppositeAt RepresentationClass.trivial)
  simp [signRightPositiveRule] at hr

theorem trivial_does_not_determine_right :
    ¬ (∀ R : WeakRepresentationRule,
        AntiOppositeOnSignsAt RepresentationClass.trivial R →
        R RepresentationClass.trivial (1 : ℤ) = Chirality.right) := by
  intro h
  have hl := h signLeftPositiveRule
    (signLeftPositiveRule_antiOppositeAt RepresentationClass.trivial)
  simp [signLeftPositiveRule] at hl

def defectMapsPositiveToLeft (R : WeakRepresentationRule) : Prop :=
  R RepresentationClass.defect (1 : ℤ) = Chirality.left

def defectMapsNegativeToRight (R : WeakRepresentationRule) : Prop :=
  R RepresentationClass.defect (-1 : ℤ) = Chirality.right

theorem defectMapsNegativeToRight_of_mapsPositiveToLeft
    (R : WeakRepresentationRule)
    (hanti : AntiOppositeOnSignsAt RepresentationClass.defect R)
    (hpos : defectMapsPositiveToLeft R) :
    defectMapsNegativeToRight R := by
  have h := hanti (1 : ℤ) (Or.inl rfl)
  have hpos' : R RepresentationClass.defect (1 : ℤ) = Chirality.left := hpos
  rw [hpos'] at h
  simpa [defectMapsNegativeToRight] using h

theorem defect_chirality_of_mapsPositiveToLeft
    (R : WeakRepresentationRule)
    (hanti : AntiOppositeOnSignsAt RepresentationClass.defect R)
    (hpos : defectMapsPositiveToLeft R)
    (N : HiddenNeutrino n) :
    R RepresentationClass.defect (leptonSign N) =
      if leptonSign N = 1 then Chirality.left else Chirality.right := by
  rcases leptonSign_eq_one_or_neg_one N with hN | hN
  · rw [hN]
    simpa [defectMapsPositiveToLeft] using hpos
  · have hneg := defectMapsNegativeToRight_of_mapsPositiveToLeft R hanti hpos
    rw [hN]
    simpa [defectMapsNegativeToRight] using hneg

theorem defect_anti_chirality_opposite
    (R : WeakRepresentationRule)
    (hanti : AntiOppositeOnSignsAt RepresentationClass.defect R)
    (N : HiddenNeutrino n) :
    R RepresentationClass.defect (leptonSign (antiHiddenNeutrino N)) =
      Chirality.opposite (R RepresentationClass.defect (leptonSign N)) := by
  rw [anti_leptonSign N]
  exact hanti (leptonSign N) (leptonSign_eq_one_or_neg_one N)

theorem defect_pair_determined_of_mapsPositiveToLeft
    (R : WeakRepresentationRule)
    (hanti : AntiOppositeOnSignsAt RepresentationClass.defect R)
    (hpos : defectMapsPositiveToLeft R)
    (N : HiddenNeutrino n) :
    (R RepresentationClass.defect (leptonSign N) =
        if leptonSign N = 1 then Chirality.left else Chirality.right) ∧
    (R RepresentationClass.defect (leptonSign (antiHiddenNeutrino N)) =
        Chirality.opposite (R RepresentationClass.defect (leptonSign N))) := by
  exact ⟨defect_chirality_of_mapsPositiveToLeft R hanti hpos N,
    defect_anti_chirality_opposite R hanti N⟩

def defectPositiveLeftRule : WeakRepresentationRule :=
  fun cls s =>
    match cls with
    | .trivial => if s = 1 then Chirality.left else Chirality.right
    | .defect => if s = 1 then Chirality.left else Chirality.right

def defectPositiveRightRule : WeakRepresentationRule :=
  fun cls s =>
    match cls with
    | .trivial => if s = 1 then Chirality.left else Chirality.right
    | .defect => if s = 1 then Chirality.right else Chirality.left

theorem defectPositiveLeftRule_antiOppositeAt :
    AntiOppositeOnSignsAt RepresentationClass.defect defectPositiveLeftRule := by
  intro s hs
  rcases hs with rfl | rfl <;> simp [defectPositiveLeftRule]

theorem defectPositiveRightRule_antiOppositeAt :
    AntiOppositeOnSignsAt RepresentationClass.defect defectPositiveRightRule := by
  intro s hs
  rcases hs with rfl | rfl <;> simp [defectPositiveRightRule]

theorem defectPositiveLeftRule_isExternalChoice :
    defectMapsPositiveToLeft defectPositiveLeftRule := by
  simp [defectMapsPositiveToLeft, defectPositiveLeftRule]

theorem defectPositiveRightRule_isAlternativeExternalChoice :
    ¬ defectMapsPositiveToLeft defectPositiveRightRule := by
  simp [defectMapsPositiveToLeft, defectPositiveRightRule]

theorem no_natural_left_from_defect_representation :
    ¬ (∀ R : WeakRepresentationRule,
        AntiOppositeOnSignsAt RepresentationClass.defect R →
        defectMapsPositiveToLeft R) := by
  intro h
  exact defectPositiveRightRule_isAlternativeExternalChoice
    (h defectPositiveRightRule defectPositiveRightRule_antiOppositeAt)

def FullWeakInteractionFromWeakRepresentation : Prop := False
def CouplingsAndCrossSectionsFromWeakRepresentation : Prop := False

theorem weak_interaction_boundary :
    ¬ FullWeakInteractionFromWeakRepresentation ∧
      ¬ CouplingsAndCrossSectionsFromWeakRepresentation := by
  simp [FullWeakInteractionFromWeakRepresentation,
    CouplingsAndCrossSectionsFromWeakRepresentation]

end ProjectionPhysics.WeakVertexRepresentation
