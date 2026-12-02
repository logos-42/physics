import ProjectionPhysics.Archive.Algebra

namespace ProjectionPhysics

def scalar2 (z : ℂ) : Mat2 := ⟨z, 0, 0, z⟩

def σ₁ : Mat2 := ⟨0, 1, 1, 0⟩
def σ₂ : Mat2 := ⟨0, cI, -cI, 0⟩
def σ₃ : Mat2 := ⟨1, 0, 0, -1⟩

theorem sigma1_sq : matMul σ₁ σ₁ = 1 := by
  apply Mat2.ext <;> apply ℂ.ext <;> simp [σ₁, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma2_sq : matMul σ₂ σ₂ = 1 := by
  apply Mat2.ext <;> apply ℂ.ext <;> simp [σ₂, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma3_sq : matMul σ₃ σ₃ = 1 := by
  apply Mat2.ext <;> apply ℂ.ext <;> simp [σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma1_sigma2_anticommute :
    matMul σ₁ σ₂ + matMul σ₂ σ₁ = 0 := by
  apply Mat2.ext <;> apply ℂ.ext <;> simp [σ₁, σ₂, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma1_sigma3_anticommute :
    matMul σ₁ σ₃ + matMul σ₃ σ₁ = 0 := by
  apply Mat2.ext <;> apply ℂ.ext <;> simp [σ₁, σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma2_sigma3_anticommute :
    matMul σ₂ σ₃ + matMul σ₃ σ₂ = 0 := by
  apply Mat2.ext <;> apply ℂ.ext <;> simp [σ₂, σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem i_emerges_from_clifford :
    matMul (matMul σ₁ σ₂) (matMul σ₁ σ₂) = -1 := by
  apply Mat2.ext <;> apply ℂ.ext <;>
    simp [σ₁, σ₂, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma1_sigma2_eq : matMul σ₁ σ₂ = matMul (scalar2 (-cI)) σ₃ := by
  unfold scalar2
  apply Mat2.ext <;> apply ℂ.ext <;>
    simp [σ₁, σ₂, σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma2_sigma1_eq : matMul σ₂ σ₁ = matMul (scalar2 cI) σ₃ := by
  unfold scalar2
  apply Mat2.ext <;> apply ℂ.ext <;>
    simp [σ₁, σ₂, σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma1_sigma3_eq : matMul σ₁ σ₃ = matMul (scalar2 cI) σ₂ := by
  unfold scalar2
  apply Mat2.ext <;> apply ℂ.ext <;>
    simp [σ₁, σ₂, σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma3_sigma1_eq : matMul σ₃ σ₁ = matMul (scalar2 (-cI)) σ₂ := by
  unfold scalar2
  apply Mat2.ext <;> apply ℂ.ext <;>
    simp [σ₁, σ₂, σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma2_sigma3_eq : matMul σ₂ σ₃ = matMul (scalar2 (-cI)) σ₁ := by
  unfold scalar2
  apply Mat2.ext <;> apply ℂ.ext <;>
    simp [σ₁, σ₂, σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma3_sigma2_eq : matMul σ₃ σ₂ = matMul (scalar2 cI) σ₁ := by
  unfold scalar2
  apply Mat2.ext <;> apply ℂ.ext <;>
    simp [σ₁, σ₂, σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

theorem sigma3_from_sigma1_sigma2 :
    σ₃ = matMul (scalar2 cI) (matMul σ₁ σ₂) := by

  unfold scalar2
  apply Mat2.ext <;> apply ℂ.ext <;>
    simp [σ₁, σ₂, σ₃, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im] <;> omega

structure Spinor where
  ψ₁ : ℂ
  ψ₂ : ℂ

theorem Spinor.ext {s t : Spinor} (h1 : s.ψ₁ = t.ψ₁) (h2 : s.ψ₂ = t.ψ₂) : s = t := by
  rcases s with ⟨ψ₁, ψ₂⟩
  rcases t with ⟨ψ₁', ψ₂'⟩
  cases h1 <;> cases h2 <;> rfl

def matMulSpinor (M : Mat2) (s : Spinor) : Spinor :=
  ⟨ M.a * s.ψ₁ + M.b * s.ψ₂, M.c * s.ψ₁ + M.d * s.ψ₂ ⟩

theorem spinor_rep_hom (M N : Mat2) (s : Spinor) :
    matMulSpinor (matMul M N) s = matMulSpinor M (matMulSpinor N s) := by
  cases s
  apply Spinor.ext <;> apply ℂ.ext <;>
    simp [matMulSpinor, matMul, ℂ.add_re, ℂ.add_im, ℂ.mul_re, ℂ.mul_im,
          Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc] <;> omega

structure CliffordEmergence (n : Nat) where

  gamma : Fin n → Mat2

  anticommute : ∀ i j : Fin n, i ≠ j →
    matMul (gamma i) (gamma j) + matMul (gamma j) (gamma i) = 0

  square_unit : ∀ i : Fin n, matMul (gamma i) (gamma i) = 1

def pauliGamma : Fin 3 → Mat2 :=
  fun i => if i = 0 then σ₁ else if i = 1 then σ₂ else σ₃

theorem pauliGamma_anticommute : ∀ i j : Fin 3, i ≠ j →
    matMul (pauliGamma i) (pauliGamma j) + matMul (pauliGamma j) (pauliGamma i) = 0 := by
  intro i j hij
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hi with hi0 | hi1 | hi2
  · rcases hj with hj0 | hj1 | hj2
    · exfalso; apply hij; apply Fin.ext; omega
    · have hi0f : i = (0 : Fin 3) := Fin.ext hi0
      have hj1f : j = (1 : Fin 3) := Fin.ext hj1
      rw [hi0f, hj1f]
      simp [pauliGamma, sigma1_sigma2_anticommute]
    · have hi0f : i = (0 : Fin 3) := Fin.ext hi0
      have hj2f : j = (2 : Fin 3) := Fin.ext hj2
      rw [hi0f, hj2f]
      simp [pauliGamma, sigma1_sigma3_anticommute]
  · rcases hj with hj0 | hj1 | hj2
    · have hi1f : i = (1 : Fin 3) := Fin.ext hi1
      have hj0f : j = (0 : Fin 3) := Fin.ext hj0
      rw [hi1f, hj0f]
      simp [pauliGamma, sigma1_sigma2_anticommute, Mat2.add_comm]
    · exfalso; apply hij; apply Fin.ext; omega
    · have hi1f : i = (1 : Fin 3) := Fin.ext hi1
      have hj2f : j = (2 : Fin 3) := Fin.ext hj2
      rw [hi1f, hj2f]
      simp [pauliGamma, sigma2_sigma3_anticommute]
  · rcases hj with hj0 | hj1 | hj2
    · have hi2f : i = (2 : Fin 3) := Fin.ext hi2
      have hj0f : j = (0 : Fin 3) := Fin.ext hj0
      rw [hi2f, hj0f]
      simp [pauliGamma, sigma1_sigma3_anticommute, Mat2.add_comm]
    · have hi2f : i = (2 : Fin 3) := Fin.ext hi2
      have hj1f : j = (1 : Fin 3) := Fin.ext hj1
      rw [hi2f, hj1f]
      simp [pauliGamma, sigma2_sigma3_anticommute, Mat2.add_comm]
    · exfalso; apply hij; apply Fin.ext; omega

theorem pauliGamma_square : ∀ i : Fin 3, matMul (pauliGamma i) (pauliGamma i) = 1 := by
  intro i
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hi with hi0 | hi1 | hi2
  · have hi0f : i = (0 : Fin 3) := Fin.ext hi0
    rw [hi0f]
    simp [pauliGamma, sigma1_sq]
  · have hi1f : i = (1 : Fin 3) := Fin.ext hi1
    rw [hi1f]
    simp [pauliGamma, sigma2_sq]
  · have hi2f : i = (2 : Fin 3) := Fin.ext hi2
    rw [hi2f]
    simp [pauliGamma, sigma3_sq]

def pauliClifford : CliffordEmergence 3 :=
  { gamma := pauliGamma
  , anticommute := pauliGamma_anticommute
  , square_unit := pauliGamma_square }

end ProjectionPhysics
