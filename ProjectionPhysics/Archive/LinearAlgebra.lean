import ProjectionPhysics.Archive.Algebra
import ProjectionPhysics.Archive.Completeness

namespace ProjectionPhysics

structure VecSpace (V : Type) [Add V] [Zero V] where
  smul : Int → V → V
  smul_zero : ∀ a : Int, smul a 0 = 0
  smul_add : ∀ (a : Int) (x y : V), smul a (x + y) = smul a x + smul a y
  add_smul : ∀ (a b : Int) (x : V), smul (a + b) x = smul a x + smul b x
  smul_smul : ∀ (a b : Int) (x : V), smul a (smul b x) = smul (a * b) x
  smul_one : ∀ x : V, smul 1 x = x
  zero_add : ∀ x : V, 0 + x = x
  add_assoc : ∀ x y z : V, (x + y) + z = x + (y + z)
  add_comm : ∀ x y : V, x + y = y + x

def cSmul (a : Int) (z : ℂ) : ℂ := ⟨a * z.re, a * z.im⟩

instance : Zero ℂ where zero := ⟨0, 0⟩

def cVecSpace : VecSpace ℂ :=
  { smul := cSmul
  , smul_zero := by intro a; apply ℂ.ext <;> simp [cSmul]
  , smul_add := by intro a x y; apply ℂ.ext <;> simp [cSmul, Int.mul_add] <;> omega
  , add_smul := by intro a b x; apply ℂ.ext <;> simp [cSmul, Int.add_mul] <;> omega
  , smul_smul := by intro a b x; apply ℂ.ext <;> simp [cSmul, Int.mul_assoc] <;> omega
  , smul_one := by intro x; apply ℂ.ext <;> simp [cSmul]
  , zero_add := by intro x; apply ℂ.ext <;> simp
  , add_assoc := by intro x y z; apply ℂ.ext <;> simp <;> omega
  , add_comm := by intro x y; apply ℂ.ext <;> simp <;> omega }

def intVecSpace : VecSpace Int :=
  { smul := fun a x => a * x
  , smul_zero := by intro a; simp
  , smul_add := by intro a x y; simp [Int.mul_add]
  , add_smul := by intro a b x; simp [Int.add_mul]
  , smul_smul := by intro a b x; simp [Int.mul_assoc]
  , smul_one := by intro x; simp
  , zero_add := by intro x; omega
  , add_assoc := by intro x y z; omega
  , add_comm := by intro x y; omega }

def LinearMap {V W : Type} [Add V] [Add W] [Zero V] [Zero W]
    (VS : VecSpace V) (WS : VecSpace W) (T : V → W) : Prop :=
  (∀ x y : V, T (x + y) = T x + T y) ∧
  (∀ (a : Int) (x : V), T (VS.smul a x) = WS.smul a (T x))

def reProj (z : ℂ) : Int := z.re

theorem reProj_add : ∀ x y : ℂ, reProj (x + y) = reProj x + reProj y := by
  intro x y
  rfl

theorem reProj_smul : ∀ (a : Int) (x : ℂ), reProj (cSmul a x) = a * reProj x := by
  intro a x
  rfl

theorem reProj_linear : LinearMap cVecSpace intVecSpace reProj := by
  constructor
  · exact reProj_add
  · intro a x
    simp [cVecSpace, intVecSpace, reProj_smul]

theorem kernel_smul_closed {V W : Type} [Add V] [Add W] [Zero V] [Zero W]
    (VS : VecSpace V) (WS : VecSpace W) (T : V → W)
    (hT : LinearMap VS WS T) {x : V} (hx : T x = 0) (a : Int) :
    T (VS.smul a x) = 0 := by
  rw [hT.2 a x, hx]
  exact WS.smul_zero a

theorem kernel_is_subspace {V W : Type} [Add V] [Add W] [Zero V] [Zero W]
    (VS : VecSpace V) (WS : VecSpace W) (T : V → W)
    (hT : LinearMap VS WS T) (_h0 : T 0 = 0) :
    (∀ x y : V, T x = 0 → T y = 0 → T (x + y) = 0) ∧
    (∀ (a : Int) (x : V), T x = 0 → T (VS.smul a x) = 0) := by
  constructor
  · intro x y hx hy
    rw [hT.1 x y, hx, hy]
    exact WS.zero_add 0
  · intro a x hx
    exact kernel_smul_closed VS WS T hT hx a

def vecSum {V : Type} [Add V] [Zero V] : (n : Nat) → (Fin n → V) → V
  | 0, _ => 0
  | n + 1, f => vecSum n (fun i : Fin n => f (Fin.castSucc i)) + f (Fin.last n)

structure Basis (V : Type) (n : Nat) [Add V] [Zero V] (VS : VecSpace V) where
  basis : Fin n → V
  span : ∀ v : V, ∃ c : Fin n → Int, v = vecSum n (fun i => VS.smul (c i) (basis i))
  independent : ∀ c : Fin n → Int,
    vecSum n (fun i => VS.smul (c i) (basis i)) = 0 → ∀ i : Fin n, c i = 0

def BasisDim {V : Type} {n : Nat} [Add V] [Zero V] {VS : VecSpace V}
    (_B : Basis V n VS) : Nat := n

structure SubBasis (V : Type) (n : Nat) [Add V] [Zero V] (VS : VecSpace V) (P : V → Prop) where
  basis : Fin n → V
  in_subspace : ∀ i : Fin n, P (basis i)
  span : ∀ v : V, P v → ∃ c : Fin n → Int, v = vecSum n (fun i => VS.smul (c i) (basis i))
  independent : ∀ c : Fin n → Int,
    vecSum n (fun i => VS.smul (c i) (basis i)) = 0 → ∀ i : Fin n, c i = 0

def SubBasisDim {V : Type} {n : Nat} [Add V] [Zero V] {VS : VecSpace V}
    {P : V → Prop} (_B : SubBasis V n VS P) : Nat := n

def kerReBasis : Fin 1 → ℂ := fun _ => cI

def imReBasis : Fin 1 → Int := fun _ => 1

def complexBasis : Fin 2 → ℂ :=
  fun i => if i.val = 0 then 1 else cI

theorem kerRe_span : ∀ z : ℂ, reProj z = 0 →
    ∃ c : Fin 1 → Int, z = vecSum 1 (fun i => cSmul (c i) (kerReBasis i)) := by
  intro z hz
  refine ⟨fun _ => z.im, ?_⟩
  apply ℂ.ext
  ·
    have hzr : z.re = 0 := hz
    simp [vecSum, cSmul, kerReBasis]
    exact hzr
  · simp [vecSum, cSmul, kerReBasis]

theorem kerRe_independent : ∀ c : Fin 1 → Int,
    vecSum 1 (fun i => cSmul (c i) (kerReBasis i)) = 0 → ∀ i : Fin 1, c i = 0 := by
  intro c hc i
  have hza : ∀ x : ℂ, 0 + x = x := cVecSpace.zero_add
  have hc' : (⟨0, c 0⟩ : ℂ) = 0 := by
    simpa [vecSum, cSmul, kerReBasis, hza] using hc
  have hc0 : c 0 = 0 := by
    have him : (⟨0, c 0⟩ : ℂ).im = (0 : ℂ).im := congrArg (fun z : ℂ => z.im) hc'
    simpa using him

  cases i with
  | mk n hn =>
    have hn0 : n = 0 := by omega
    subst n
    exact hc0

def kerReBasisInst : SubBasis ℂ 1 cVecSpace (fun z => reProj z = 0) :=
  { basis := kerReBasis
  , in_subspace := by intro i; simp [kerReBasis, reProj]
  , span := kerRe_span
  , independent := kerRe_independent }

theorem imRe_span : ∀ v : Int, ∃ c : Fin 1 → Int,
    v = vecSum 1 (fun i => intVecSpace.smul (c i) (imReBasis i)) := by
  intro v
  refine ⟨fun _ => v, ?_⟩
  simp [vecSum, imReBasis, intVecSpace]

theorem imRe_independent : ∀ c : Fin 1 → Int,
    vecSum 1 (fun i => intVecSpace.smul (c i) (imReBasis i)) = 0 → ∀ i : Fin 1, c i = 0 := by
  intro c hc i
  have hc0 : c 0 = 0 := by
    simpa [vecSum, imReBasis, intVecSpace, Int.mul_one] using hc

  cases i with
  | mk n hn =>
    have hn0 : n = 0 := by omega
    subst n
    exact hc0

def imReBasisInst : Basis Int 1 intVecSpace :=
  { basis := imReBasis
  , span := imRe_span
  , independent := imRe_independent }

theorem complex_span : ∀ z : ℂ, ∃ c : Fin 2 → Int,
    z = vecSum 2 (fun i => cSmul (c i) (complexBasis i)) := by
  intro z
  refine ⟨fun i => if i.val = 0 then z.re else z.im, ?_⟩
  apply ℂ.ext
  · simp [vecSum, cSmul, complexBasis]
  · simp [vecSum, cSmul, complexBasis]

theorem complex_independent : ∀ c : Fin 2 → Int,
    vecSum 2 (fun i => cSmul (c i) (complexBasis i)) = 0 → ∀ i : Fin 2, c i = 0 := by
  intro c hc i
  have hc0 : c 0 = 0 := by
    have hre : (vecSum 2 (fun i => cSmul (c i) (complexBasis i))).re = (0 : ℂ).re :=
      congrArg (fun z : ℂ => z.re) hc
    simpa [vecSum, cSmul, complexBasis, Int.mul_one, cVecSpace] using hre
  have hc1 : c 1 = 0 := by
    have him : (vecSum 2 (fun i => cSmul (c i) (complexBasis i))).im = (0 : ℂ).im :=
      congrArg (fun z : ℂ => z.im) hc
    simpa [vecSum, cSmul, complexBasis, Int.mul_one, cVecSpace] using him

  have hval : i.val = 0 ∨ i.val = 1 := by omega
  rcases hval with h0 | h1
  · have hi : i = 0 := Fin.ext h0
    rw [hi]
    exact hc0
  · have hi : i = 1 := Fin.ext h1
    rw [hi]
    exact hc1

def complexBasisInst : Basis ℂ 2 cVecSpace :=
  { basis := complexBasis
  , span := complex_span
  , independent := complex_independent }

theorem rank_nullity_complex_re :
    BasisDim complexBasisInst = SubBasisDim kerReBasisInst + BasisDim imReBasisInst := by
  rfl

structure BiForm (V : Type) [Add V] [Zero V] (VS : VecSpace V) where
  B : V → V → Int
  add_left : ∀ x y z : V, B (x + y) z = B x z + B y z
  add_right : ∀ x y z : V, B x (y + z) = B x y + B x z
  sym : ∀ x y : V, B x y = B y x

def quadOfBiForm {V : Type} [Add V] [Zero V] {VS : VecSpace V}
    (bf : BiForm V VS) (x : V) : Int :=
  bf.B x x

theorem polarization {V : Type} [Add V] [Zero V] {VS : VecSpace V}
    (bf : BiForm V VS) :
    ∀ x y : V, 2 * bf.B x y = quadOfBiForm bf (x + y) - quadOfBiForm bf x - quadOfBiForm bf y := by
  intro x y
  unfold quadOfBiForm

  rw [bf.add_left, bf.add_right, bf.add_right, bf.sym]
  omega

theorem quad_zero {V : Type} [Add V] [Zero V] {VS : VecSpace V}
    (bf : BiForm V VS) : quadOfBiForm bf 0 = 0 := by
  unfold quadOfBiForm

  have hz : (0 : V) + 0 = 0 := VS.zero_add 0
  have h : bf.B 0 0 = bf.B 0 0 + bf.B 0 0 := by
    rw [← bf.add_left, hz]
  omega

instance : Nonempty ℂ := Nonempty.intro (⟨0, 0⟩ : ℂ)

theorem cOrthogonalDecomp (z : ℂ) :
    z = cSmul (z.re) 1 + cSmul (z.im) cI := by
  apply ℂ.ext <;> simp [cSmul] <;> omega

theorem cOrthogonalDecomp_unique (z : ℂ) {a b : Int}
    (hz : z = cSmul a 1 + cSmul b cI) : a = z.re ∧ b = z.im := by
  have hre : z.re = a := by
    have h := congrArg (fun w : ℂ => w.re) hz
    simp [cSmul] at h
    omega
  have him : z.im = b := by
    have h := congrArg (fun w : ℂ => w.im) hz
    simp [cSmul] at h
    omega
  exact ⟨hre.symm, him.symm⟩

def kernelComponentC (z : ℂ) : KernelOf reProj :=
  ⟨cSmul (z.im) cI, by simp [reProj, cSmul]⟩

theorem kernelComponentC_im (z : ℂ) : (kernelComponentC z).val.im = z.im := by
  simp [kernelComponentC, cSmul, cI]

def kernelInvC (k : KernelOf reProj) : Int :=
  k.val.im * k.val.im

def cNormSq (z : ℂ) : Int := z.re * z.re + z.im * z.im

theorem completeness_complex (z : ℂ) :
    cNormSq z = (reProj z) * (reProj z) + kernelInvC (kernelComponentC z) := by
  simp [cNormSq, reProj, kernelInvC, kernelComponentC_im]

theorem observable_factors_through_re (I : ℂ → Int) (hI : IsObservable reProj I) :
    ∃ J : Int → Int, ∀ z : ℂ, I z = J (reProj z) :=
  invariant_factor_through_projection reProj I hI

def completenessComplex : RepresentationCompleteness ℂ Int reProj :=
  { hadd := reProj_add
  , non_injective := by
      refine ⟨cI, 0, ?_, ?_⟩
      · intro h
        have him := congrArg (fun z : ℂ => z.im) h
        simp [cI] at him
      · rfl
  , Q := fun v => v * v
  , Q_quadratic := by simp
  , kernelComponent := kernelComponentC
  , κ := kernelInvC
  , complete := by
      intro I hI
      exact invariant_factor_through_projection reProj I hI }

theorem kernelInv_zero_of_zero {k : KernelOf reProj} (hk : k.val = 0) :
    kernelInvC k = 0 := by
  simp [kernelInvC, hk]

end ProjectionPhysics
