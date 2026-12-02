import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ProjectionPhysics.HiddenFiberSpectrum

open scoped BigOperators

abbrev HiddenVector (ι : Type) := ι → ℝ

def dot [Fintype ι] (u v : HiddenVector ι) : ℝ :=
  ∑ i : ι, u i * v i

def normSq [Fintype ι] (u : HiddenVector ι) : ℝ :=
  ∑ i : ι, (u i) ^ 2

theorem normSq_nonneg [Fintype ι] (u : HiddenVector ι) : 0 ≤ normSq u := by
  unfold normSq
  exact Finset.sum_nonneg (fun i hi => sq_nonneg (u i))

def reverseVector (u : HiddenVector ι) : HiddenVector ι :=
  fun i => -u i

theorem normSq_reverse [Fintype ι] (u : HiddenVector ι) :
    normSq (reverseVector u) = normSq u := by
  unfold normSq reverseVector
  apply Finset.sum_congr rfl
  intro i hi
  ring

structure HiddenVibration (ι : Type) [Fintype ι] where
  amplitude : HiddenVector ι
  freqSq : ℝ
  freqSq_nonneg : 0 ≤ freqSq
  nonzero : ∃ i : ι, amplitude i ≠ 0

def vibrationMassSq [Fintype ι] (v : HiddenVibration ι) : ℝ :=
  v.freqSq * normSq v.amplitude

theorem vibrationMassSq_nonneg [Fintype ι] (v : HiddenVibration ι) :
    0 ≤ vibrationMassSq v := by
  unfold vibrationMassSq
  exact mul_nonneg v.freqSq_nonneg (normSq_nonneg v.amplitude)

def reverseVibration [Fintype ι] (v : HiddenVibration ι) : HiddenVibration ι :=
  { amplitude := reverseVector v.amplitude
    freqSq := v.freqSq
    freqSq_nonneg := v.freqSq_nonneg
    nonzero := by
      rcases v.nonzero with ⟨i, hi⟩
      exact ⟨i, by simpa [reverseVector] using neg_ne_zero.mpr hi⟩ }

theorem reverseVibration_mass [Fintype ι] (v : HiddenVibration ι) :
    vibrationMassSq (reverseVibration v) = vibrationMassSq v := by
  unfold vibrationMassSq reverseVibration
  rw [normSq_reverse]

structure SpectralBasis (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] where
  modes : κ → HiddenVector ι
  eigenvalues : κ → ℝ
  eigenvalue_nonneg : ∀ k, 0 ≤ eigenvalues k
  orthonormal : ∀ k l, dot (modes k) (modes l) = if k = l then 1 else 0
  parseval : ∀ u v : HiddenVector ι,
      dot u v = ∑ k : κ, dot u (modes k) * dot v (modes k)

def modeMassSq [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : SpectralBasis ι κ) (k : κ) : ℝ :=
  B.eigenvalues k * normSq (B.modes k)

theorem modeMassSq_nonneg [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : SpectralBasis ι κ) (k : κ) : 0 ≤ modeMassSq B k := by
  unfold modeMassSq
  exact mul_nonneg (B.eigenvalue_nonneg k) (normSq_nonneg (B.modes k))

structure FlavourSpectrum (ι α κ : Type)
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] where
  basis : SpectralBasis ι κ
  sources : α → HiddenVector ι
  source_orthonormal : ∀ a b, dot (sources a) (sources b) = if a = b then 1 else 0

def pmns [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (F : FlavourSpectrum ι α κ) : α → κ → ℝ :=
  fun a k => dot (F.sources a) (F.basis.modes k)

def rowUnitaryReal [Fintype κ] [Fintype α] [DecidableEq α]
    (U : α → κ → ℝ) : Prop :=
  ∀ a b : α, ∑ k : κ, U a k * U b k = if a = b then 1 else 0

theorem pmns_row_unitary [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (F : FlavourSpectrum ι α κ) : rowUnitaryReal (pmns F) := by
  intro a b
  unfold pmns
  calc
    (∑ k : κ, dot (F.sources a) (F.basis.modes k) *
        dot (F.sources b) (F.basis.modes k))
        = dot (F.sources a) (F.sources b) := by
            exact (F.basis.parseval (F.sources a) (F.sources b)).symm
    _ = if a = b then 1 else 0 := F.source_orthonormal a b

def ThreeFlavoursFromSpectrum : Prop := False

theorem three_flavours_not_assumed : ¬ ThreeFlavoursFromSpectrum := by
  intro h
  exact h

end ProjectionPhysics.HiddenFiberSpectrum
