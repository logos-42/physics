import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.NeutrinoHiddenFiber

namespace ProjectionPhysics.NeutrinoPhenomenology

open ProjectionPhysics
open ProjectionPhysics.NeutrinoHiddenFiber
open ProjectionPhysics.VibrationStatistics

inductive WeakHandedness where
  | left | right
  deriving DecidableEq

def flipHandedness : WeakHandedness → WeakHandedness
  | .left => .right
  | .right => .left

@[ext]
structure NeutrinoState where
  e : Excitation
  leptonSign : ℤ
  weakHandedness : WeakHandedness

def weakAllowed (s : NeutrinoState) : Prop :=
  (s.weakHandedness = .left ∧ s.leptonSign = 1) ∨
  (s.weakHandedness = .right ∧ s.leptonSign = -1)

noncomputable def nuL : NeutrinoState :=
  { e := neutrinoLeft, leptonSign := 1, weakHandedness := .left }

noncomputable def nuR : NeutrinoState :=
  { e := neutrinoRight, leptonSign := 1, weakHandedness := .right }

noncomputable def antiNuR : NeutrinoState :=
  { e := neutrinoRight, leptonSign := -1, weakHandedness := .right }

noncomputable def antiNuL : NeutrinoState :=
  { e := neutrinoLeft, leptonSign := -1, weakHandedness := .left }

theorem weakAllowed_nuL : weakAllowed nuL := by
  simp [weakAllowed, nuL]

theorem not_weakAllowed_nuR : ¬ weakAllowed nuR := by
  simp [weakAllowed, nuR]

theorem weakAllowed_antiNuR : weakAllowed antiNuR := by
  simp [weakAllowed, antiNuR]

theorem not_weakAllowed_antiNuL : ¬ weakAllowed antiNuL := by
  simp [weakAllowed, antiNuL]

theorem nuL_neutral : IsNeutral nuL.e := by
  simpa [nuL] using neutrinoLeft_neutral

theorem antiNuR_neutral : IsNeutral antiNuR.e := by
  simpa [antiNuR] using neutrinoRight_neutral

theorem nuL_antiNuR_same_divergence :
    nuL.e.divergence = antiNuR.e.divergence := by
  norm_num [nuL, antiNuR, neutrinoLeft, neutrinoRight, neutrinoLike]

theorem nuL_antiNuR_opposite_leptonSign :
    nuL.leptonSign = -antiNuR.leptonSign := by
  norm_num [nuL, antiNuR]

noncomputable def conjugateExcitation (e : Excitation) : Excitation :=
  { e with hiddenPhase := conjugatePhase e.hiddenPhase }

noncomputable def antiState (s : NeutrinoState) : NeutrinoState :=
  { e := conjugateExcitation s.e
    leptonSign := -s.leptonSign
    weakHandedness := flipHandedness s.weakHandedness }

theorem antiState_nuL : antiState nuL = antiNuR := by
  ext <;> simp [antiState, nuL, antiNuR, conjugateExcitation,
    neutrinoLeft, neutrinoRight, neutrinoLike, conjugatePhase, flipHandedness]

theorem antiState_antiNuR : antiState antiNuR = nuL := by
  ext <;> simp [antiState, nuL, antiNuR, conjugateExcitation,
    neutrinoLeft, neutrinoRight, neutrinoLike, conjugatePhase, flipHandedness]

theorem antiState_involutive (s : NeutrinoState) : antiState (antiState s) = s := by
  ext <;> simp [antiState, conjugateExcitation, conjugatePhase, flipHandedness]
  cases s.weakHandedness <;> rfl

theorem weakAllowed_anti_iff (s : NeutrinoState) :
    weakAllowed s ↔ weakAllowed (antiState s) := by
  cases s with
  | mk e l w =>
      cases w
      · simp [weakAllowed, antiState, flipHandedness]
      · simp [weakAllowed, antiState, flipHandedness]
        constructor <;> intro h <;> linarith

structure HiddenMixing where
  coupling : ℝ
  baseMass : ℝ

def massSq (m : HiddenMixing) : ℝ :=
  m.coupling ^ 2 * m.baseMass ^ 2

theorem massSq_nonneg (m : HiddenMixing) : 0 ≤ massSq m := by
  unfold massSq
  exact mul_nonneg (sq_nonneg m.coupling) (sq_nonneg m.baseMass)

theorem massSq_eq_zero_iff (m : HiddenMixing) :
    massSq m = 0 ↔ m.coupling = 0 ∨ m.baseMass = 0 := by
  unfold massSq
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hc | hb
    · left
      exact sq_eq_zero_iff.mp hc
    · right
      exact sq_eq_zero_iff.mp hb
  · rintro (hc | hb)
    · simp [hc]
    · simp [hb]

theorem massless_iff_no_mixing {m : HiddenMixing} (hb : m.baseMass ≠ 0) :
    massSq m = 0 ↔ m.coupling = 0 := by
  rw [massSq_eq_zero_iff]
  constructor
  · rintro (hc | hb0)
    · exact hc
    · exact False.elim (hb hb0)
  · intro hc
    exact Or.inl hc

structure Oscillation where
  theta : ℝ
  m1sq : ℝ
  m2sq : ℝ
  baseline : ℝ
  energy : ℝ

def deltaMassSq (o : Oscillation) : ℝ := o.m2sq - o.m1sq

noncomputable def oscPhase (o : Oscillation) : ℝ :=
  deltaMassSq o * o.baseline / (4 * o.energy)

noncomputable def oscProb (o : Oscillation) : ℝ :=
  (Real.sin (2 * o.theta)) ^ 2 * (Real.sin (oscPhase o)) ^ 2

theorem no_osc_zero_mixing {o : Oscillation} (h : Real.sin (2 * o.theta) = 0) :
    oscProb o = 0 := by
  simp [oscProb, h]

theorem no_osc_degenerate {o : Oscillation} (h : o.m1sq = o.m2sq) :
    oscProb o = 0 := by
  simp [oscProb, oscPhase, deltaMassSq, h]

structure HiddenNeutrinoModel where
  mixing : HiddenMixing
  osc : Oscillation
  theta_is_coupling : osc.theta = mixing.coupling

theorem no_hidden_mixing_no_mass_no_osc
    (M : HiddenNeutrinoModel) (hb : M.mixing.baseMass ≠ 0)
    (h : M.mixing.coupling = 0) :
    massSq M.mixing = 0 ∧ oscProb M.osc = 0 := by
  constructor
  · exact (massless_iff_no_mixing hb).2 h
  · have htheta : Real.sin (2 * M.osc.theta) = 0 := by
      rw [M.theta_is_coupling, h]
      norm_num
    exact no_osc_zero_mixing htheta

end ProjectionPhysics.NeutrinoPhenomenology
