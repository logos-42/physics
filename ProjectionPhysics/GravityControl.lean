import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import ProjectionPhysics.Archive.ProjectionAlgebra
import ProjectionPhysics.Explorations.SpaceField3D

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
namespace ProjectionPhysics.GravityControl
open ProjectionPhysics (IsProjection ComplementaryProjection)

variable {ι : Type} [DecidableEq ι]

def regionMean (A : Finset ι) (v : ι → ℝ) : ℝ :=
  A.sum v / (A.card : ℝ)

def flatten (A : Finset ι) (v : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ A then regionMean A v else v i

def fluctuation (A : Finset ι) (v : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ A then v i - regionMean A v else 0

def fluctuationEnergy (A : Finset ι) (v : ι → ℝ) : ℝ :=
  A.sum (fun i => (v i - regionMean A v) ^ 2)

def regionInner (A : Finset ι) (u v : ι → ℝ) : ℝ :=
  A.sum (fun i => (u i - regionMean A u) * (v i - regionMean A v))

def commutes (P Q : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ v : ι → ℝ, P (Q v) = Q (P v)

lemma flatten_apply_mem {A : Finset ι} {v : ι → ℝ} {i : ι} (h : i ∈ A) :
    flatten A v i = regionMean A v := ite_eq_left h

lemma flatten_apply_not_mem {A : Finset ι} {v : ι → ℝ} {i : ι} (h : i ∉ A) :
    flatten A v i = v i := ite_eq_right h

lemma card_cast_ne_zero {A : Finset ι} (hA : A.Nonempty) : (A.card : ℝ) ≠ 0 := by
  have hpos : 0 < A.card := Finset.card_pos.mpr hA
  exact_mod_cast (ne_of_gt hpos)

lemma regionMean_congr {A : Finset ι} {u w : ι → ℝ} (h : ∀ j ∈ A, u j = w j) :
    regionMean A u = regionMean A w := by
  unfold regionMean
  rw [Finset.sum_congr rfl h]

lemma regionMean_eq_of_const {B : Finset ι} (hB : B.Nonempty) {u : ι → ℝ} {c : ℝ}
    (hu : ∀ i ∈ B, u i = c) : regionMean B u = c := by
  unfold regionMean
  rw [Finset.sum_congr rfl hu, Finset.sum_const, nsmul_eq_mul]
  field_simp [card_cast_ne_zero hB]

theorem flatten_idempotent (A : Finset ι) (hA : A.Nonempty) (v : ι → ℝ) :
    flatten A (flatten A v) = flatten A v := by
  funext i
  by_cases hi : i ∈ A
  · rw [flatten_apply_mem hi, flatten_apply_mem hi]
    exact regionMean_eq_of_const hA (fun j hj => flatten_apply_mem hj)
  · rw [flatten_apply_not_mem hi, flatten_apply_not_mem hi]

theorem fluctuation_sum_zero (A : Finset ι) (v : ι → ℝ) :
    A.sum (fun i => v i - regionMean A v) = 0 := by
  unfold regionMean
  by_cases hcard : A.card = 0
  · rw [Finset.card_eq_zero.mp hcard]
    simp
  · have hcardR : (A.card : ℝ) ≠ 0 := by exact_mod_cast hcard
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcardR]
    ring

lemma flatten_add (A : Finset ι) (u v : ι → ℝ) :
    flatten A (u + v) = flatten A u + flatten A v := by
  have hmean : regionMean A (u + v) = regionMean A u + regionMean A v := by
    change regionMean A (fun i => u i + v i) = regionMean A u + regionMean A v
    unfold regionMean
    rw [Finset.sum_add_distrib, add_div]
  funext i
  by_cases hi : i ∈ A <;> simp [flatten, hmean, hi, Pi.add_apply]

lemma flatten_sub (A : Finset ι) (u v : ι → ℝ) :
    flatten A (u - v) = flatten A u - flatten A v := by
  have hmean : regionMean A (u - v) = regionMean A u - regionMean A v := by
    change regionMean A (fun i => u i - v i) = regionMean A u - regionMean A v
    unfold regionMean
    rw [Finset.sum_sub_distrib, sub_div]
  funext i
  by_cases hi : i ∈ A <;> simp [flatten, hmean, hi, Pi.sub_apply]

theorem fluctuationEnergy_nonneg (A : Finset ι) (v : ι → ℝ) :
    0 ≤ fluctuationEnergy A v := by
  unfold fluctuationEnergy
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem fluctuationEnergy_eq_zero_iff (A : Finset ι) (v : ι → ℝ) :
    fluctuationEnergy A v = 0 ↔ ∀ i ∈ A, v i = regionMean A v := by
  constructor
  · intro h i hi
    have hnonneg : ∀ j ∈ A, 0 ≤ (v j - regionMean A v) ^ 2 :=
      fun j _ => sq_nonneg _
    have hzero : (v i - regionMean A v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i hi
    have hroot : v i - regionMean A v = 0 := sq_eq_zero_iff.mp hzero
    linarith
  · intro h
    unfold fluctuationEnergy
    apply Finset.sum_eq_zero
    intro i hi
    rw [h i hi]
    ring

theorem flatten_kills_energy (A : Finset ι) (hA : A.Nonempty) (v : ι → ℝ) :
    fluctuationEnergy A (flatten A v) = 0 := by
  rw [fluctuationEnergy_eq_zero_iff]
  intro i hi
  rw [flatten_apply_mem hi]
  exact (regionMean_eq_of_const hA (fun j hj => flatten_apply_mem hj)).symm

theorem flat_flow_zero_potential_gradient (v : ℤ → ℝ) (c : ℝ)
    (h : ∀ i : ℤ, v i = c) (i : ℤ) :
    SpaceField3D.Dx (fun _ x _ _ => (v x) ^ 2 / 2) 0 i 0 0 = 0 := by
  unfold SpaceField3D.Dx
  simp [h]

theorem polarization (A : Finset ι) (u v : ι → ℝ) :
    fluctuationEnergy A (u + v) =
      fluctuationEnergy A u + fluctuationEnergy A v + 2 * regionInner A u v := by
  have hmean : regionMean A (u + v) = regionMean A u + regionMean A v := by
    change regionMean A (fun i => u i + v i) = regionMean A u + regionMean A v
    unfold regionMean
    rw [Finset.sum_add_distrib, add_div]
  unfold fluctuationEnergy regionInner
  rw [hmean]
  have hterm : ∀ i, ((u + v) i - (regionMean A u + regionMean A v)) ^ 2 =
      (u i - regionMean A u) ^ 2 + (v i - regionMean A v) ^ 2 +
        2 * ((u i - regionMean A u) * (v i - regionMean A v)) := by
    intro i
    simp only [Pi.add_apply]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem energy_eq_inner_self (A : Finset ι) (v : ι → ℝ) :
    fluctuationEnergy A v = regionInner A v v := by
  unfold fluctuationEnergy regionInner
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fluctuation_orthogonal_constant (A : Finset ι) (v : ι → ℝ) (c : ℝ) :
    regionInner A v (fun _ => c) = 0 := by
  unfold regionInner
  calc A.sum (fun i => (v i - regionMean A v) * ((fun _ : ι => c) i - regionMean A (fun _ => c)))
      = A.sum (fun i => (v i - regionMean A v) * 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [regionMean_eq_of_const ⟨i, hi⟩ (fun j hj => rfl)]
        simp
    _ = 0 := by simp

lemma flatten_sub_eq_zero (A : Finset ι) (hA : A.Nonempty) (v : ι → ℝ) :
    flatten A (v - flatten A v) = 0 := by
  rw [flatten_sub, flatten_idempotent A hA]
  exact sub_self _

def flattenComplementary (A : Finset ι) (hA : A.Nonempty) :
    ComplementaryProjection (ι → ℝ) where
  P := flatten A
  Q := fun v => v - flatten A v
  idemP := fun v => flatten_idempotent A hA v
  idemQ := by
    intro v
    have hzero : flatten A (v - flatten A v) = 0 := by
      rw [flatten_sub, flatten_idempotent A hA]
      exact sub_self _
    have : v - flatten A v - flatten A (v - flatten A v) = v - flatten A v - 0 := by
      rw [hzero]
    rw [this, sub_zero]
  ortho := by
    intro v
    constructor
    · exact flatten_sub_eq_zero A hA v
    · have hzero : flatten A v - flatten A (flatten A v) = 0 := by
        rw [flatten_idempotent A hA]
        exact sub_self _
      exact hzero
  complete := by
    intro v
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

theorem flatten_isProjection (A : Finset ι) (hA : A.Nonempty) :
    IsProjection (flatten A) :=
  fun v => flatten_idempotent A hA v

lemma sum_flatten_of_subset {A B : Finset ι} (h : B ⊆ A) (v : ι → ℝ) :
    A.sum (flatten B v) = A.sum v := by
  have hsplit : A.sum (flatten B v) =
      (A \ B).sum (flatten B v) + B.sum (flatten B v) := (Finset.sum_sdiff h).symm
  have hsplitv : A.sum v = (A \ B).sum v + B.sum v := (Finset.sum_sdiff h).symm
  have hout : (A \ B).sum (flatten B v) = (A \ B).sum v := by
    apply Finset.sum_congr rfl
    intro i hi
    exact flatten_apply_not_mem (Finset.mem_sdiff.mp hi).2
  have hB : B.sum (flatten B v) = B.sum v := by
    have hconst : B.sum (flatten B v) = B.sum (fun _ => regionMean B v) :=
      Finset.sum_congr rfl (fun i hi => flatten_apply_mem hi)
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hzero := fluctuation_sum_zero B v
    have hexp : B.sum (fun i => v i - regionMean B v) =
        B.sum v - (B.card : ℝ) * regionMean B v := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hexp] at hzero
    linarith
  rw [hsplit, hsplitv, hout, hB]

lemma regionMean_flatten_of_subset {A B : Finset ι} (h : B ⊆ A) (v : ι → ℝ) :
    regionMean A (flatten B v) = regionMean A v := by
  unfold regionMean
  rw [sum_flatten_of_subset h v]

theorem flatten_commute_of_disjoint (A B : Finset ι) (h : Disjoint A B) :
    commutes (flatten A) (flatten B) := by
  intro v
  have hB_A : ∀ j ∈ A, flatten B v j = v j := by
    intro j hj
    exact flatten_apply_not_mem (fun hjb => (Finset.disjoint_left.mp h) hj hjb)
  have hA_B : ∀ j ∈ B, flatten A v j = v j := by
    intro j hj
    exact flatten_apply_not_mem (fun hja => (Finset.disjoint_left.mp h) hja hj)
  funext i
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := fun hb => (Finset.disjoint_left.mp h) hiA hb
    have h1 : flatten A (flatten B v) i = regionMean A v := by
      rw [flatten_apply_mem hiA, regionMean_congr hB_A]
    have h2 : flatten B (flatten A v) i = regionMean A v := by
      rw [flatten_apply_not_mem hiB, flatten_apply_mem hiA]
    rw [h1, h2]
  · by_cases hiB : i ∈ B
    · have h1 : flatten A (flatten B v) i = regionMean B v := by
        rw [flatten_apply_not_mem hiA, flatten_apply_mem hiB]
      have h2 : flatten B (flatten A v) i = regionMean B v := by
        rw [flatten_apply_mem hiB, regionMean_congr hA_B]
      rw [h1, h2]
    · have h1 : flatten A (flatten B v) i = v i := by
        rw [flatten_apply_not_mem hiA, flatten_apply_not_mem hiB]
      have h2 : flatten B (flatten A v) i = v i := by
        rw [flatten_apply_not_mem hiB, flatten_apply_not_mem hiA]
      rw [h1, h2]

theorem flatten_commute_of_subset {A B : Finset ι} (h : B ⊆ A) :
    commutes (flatten A) (flatten B) := by
  intro v
  funext i
  by_cases hiA : i ∈ A
  · by_cases hiB : i ∈ B
    · have h1 : flatten A (flatten B v) i = regionMean A v := by
        rw [flatten_apply_mem hiA, regionMean_flatten_of_subset h v]
      have h2 : flatten B (flatten A v) i = regionMean A v := by
        rw [flatten_apply_mem hiB]
        exact regionMean_eq_of_const ⟨i, hiB⟩ (fun j hj => flatten_apply_mem (h hj))
      rw [h1, h2]
    · have h1 : flatten A (flatten B v) i = regionMean A v := by
        rw [flatten_apply_mem hiA, regionMean_flatten_of_subset h v]
      have h2 : flatten B (flatten A v) i = regionMean A v := by
        rw [flatten_apply_not_mem hiB, flatten_apply_mem hiA]
      rw [h1, h2]
  · have hiB : i ∉ B := fun hb => hiA (h hb)
    have h1 : flatten A (flatten B v) i = v i := by
      rw [flatten_apply_not_mem hiA, flatten_apply_not_mem hiB]
    have h2 : flatten B (flatten A v) i = v i := by
      rw [flatten_apply_not_mem hiB, flatten_apply_not_mem hiA]
    rw [h1, h2]

theorem flatten_absorb_of_subset {A B : Finset ι} (h : B ⊆ A) (v : ι → ℝ) :
    flatten A (flatten B v) = flatten A v := by
  funext i
  by_cases hiA : i ∈ A
  · rw [flatten_apply_mem hiA, regionMean_flatten_of_subset h v, flatten_apply_mem hiA]
  · have hiB : i ∉ B := fun hb => hiA (h hb)
    rw [flatten_apply_not_mem hiA, flatten_apply_not_mem hiA, flatten_apply_not_mem hiB]

theorem flatten_commute_self (A : Finset ι) :
    commutes (flatten A) (flatten A) :=
  fun _ => rfl

theorem flatten_not_commute_overlap :
    ¬ commutes (flatten ({0, 1} : Finset (Fin 3))) (flatten ({1, 2} : Finset (Fin 3))) := by
  intro h
  have h1 := congrFun (h ![1, 0, 0]) 1
  have hL : flatten ({0, 1} : Finset (Fin 3))
      (flatten ({1, 2} : Finset (Fin 3)) ![1, 0, 0]) 1 = 1 / 2 := by
    simp (config := { decide := true }) [flatten, regionMean]
  have hR : flatten ({1, 2} : Finset (Fin 3))
      (flatten ({0, 1} : Finset (Fin 3)) ![1, 0, 0]) 1 = 1 / 4 := by
    simp (config := { decide := true }) [flatten, regionMean]
    norm_num
  rw [hL, hR] at h1
  have hbad : (1 : ℝ) / 2 ≠ 1 / 4 := by norm_num
  exact hbad h1

def flattenCost (A : Finset ι) (v : ι → ℝ) (κ : ℝ) : ℝ :=
  κ * fluctuationEnergy A v / 2

theorem flattenCost_nonneg (A : Finset ι) (v : ι → ℝ) (κ : ℝ) (hκ : 0 < κ) :
    0 ≤ flattenCost A v κ := by
  unfold flattenCost
  apply div_nonneg
  · exact mul_nonneg (le_of_lt hκ) (fluctuationEnergy_nonneg A v)
  · norm_num

theorem flattenCost_eq_zero_iff (A : Finset ι) (v : ι → ℝ) (κ : ℝ) (hκ : κ ≠ 0) :
    flattenCost A v κ = 0 ↔ ∀ i ∈ A, v i = regionMean A v := by
  unfold flattenCost
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · rcases mul_eq_zero.mp h with hk0 | hE
      · exact absurd hk0 hκ
      · exact (fluctuationEnergy_eq_zero_iff A v).mp hE
    · exact absurd h two_ne_zero
  · intro h
    left
    exact mul_eq_zero.mpr (Or.inr ((fluctuationEnergy_eq_zero_iff A v).mpr h))

def GRAVITY_CONTROL_SCOPE : String :=
  "控制代数骨架: 基元=起伏能量二次型(GCA2) + 极化→内积(GCA3) + 正交分解(GCA4) + 互补投影对(GCA5,复用PA2) + 布尔边界=层状族(GCA6a 不交/GCA6b 嵌套吸收) vs 非交换见证(GCA6c 部分重叠) + 代价二次型(GCA7); μ主动产生=第二输入缺口; 无新物理预言"

end ProjectionPhysics.GravityControl
