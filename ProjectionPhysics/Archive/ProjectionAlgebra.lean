import ProjectionPhysics.Archive.HiddenSpace

namespace ProjectionPhysics

def IsProjection {V : Type} (P : V → V) : Prop :=
  ∀ x : V, P (P x) = P x

theorem comp_of_commuting_projections_is_projection {V : Type} (P Q : V → V)
    (hP : IsProjection P) (hQ : IsProjection Q) (hcomm : ∀ x : V, P (Q x) = Q (P x)) :
    IsProjection (fun x : V => P (Q x)) := by
  intro x
  dsimp
  have hswap : Q (P (Q x)) = P (Q (Q x)) := (hcomm (Q x)).symm
  rw [hswap]
  rw [hQ x]
  rw [hP (Q x)]

structure ComplementaryProjection (V : Type) [Add V] [Zero V] where
  P : V → V
  Q : V → V
  idemP : ∀ x : V, P (P x) = P x
  idemQ : ∀ x : V, Q (Q x) = Q x
  ortho : ∀ x : V, P (Q x) = 0 ∧ Q (P x) = 0
  complete : ∀ x : V, P x + Q x = x

def hiddenImProj (z : ℂ) : ℂ := ⟨0, z.im⟩

theorem hiddenImProj_re : (hiddenImProj z).re = 0 := rfl

theorem hiddenImProj_im : (hiddenImProj z).im = z.im := rfl

theorem hiddenImProj_idempotent (z : ℂ) : hiddenImProj (hiddenImProj z) = hiddenImProj z := by
  apply ℂ.ext <;> simp [hiddenImProj]

theorem hiddenReProj_comp_im_zero (z : ℂ) : hiddenReProj (hiddenImProj z) = 0 := by
  apply ℂ.ext <;> simp [hiddenReProj, hiddenImProj, realEmbed, reProj]

theorem hiddenImProj_comp_re_zero (z : ℂ) : hiddenImProj (hiddenReProj z) = 0 := by
  apply ℂ.ext <;> simp [hiddenReProj, hiddenImProj, realEmbed, reProj]

theorem hiddenProj_complete (z : ℂ) : hiddenReProj z + hiddenImProj z = z := by
  apply ℂ.ext <;> simp [hiddenReProj, hiddenImProj, realEmbed, reProj] <;> omega

theorem hiddenImProj_linear : LinearMap cVecSpace cVecSpace hiddenImProj := by
  constructor
  · intro x y
    apply ℂ.ext <;> simp [hiddenImProj]
  · intro a x
    apply ℂ.ext <;> simp [hiddenImProj, cSmul, cVecSpace]

def realImagProjection : ComplementaryProjection ℂ :=
  { P := hiddenReProj
  , Q := hiddenImProj
  , idemP := hiddenReProj_idempotent
  , idemQ := hiddenImProj_idempotent
  , ortho := by
      intro z
      constructor
      · exact hiddenReProj_comp_im_zero z
      · exact hiddenImProj_comp_re_zero z
  , complete := hiddenProj_complete }

theorem comp_table_re_re (z : ℂ) : hiddenReProj (hiddenReProj z) = hiddenReProj z :=
  hiddenReProj_idempotent z

theorem comp_table_im_im (z : ℂ) : hiddenImProj (hiddenImProj z) = hiddenImProj z :=
  hiddenImProj_idempotent z

theorem comp_table_re_im (z : ℂ) : hiddenReProj (hiddenImProj z) = 0 :=
  hiddenReProj_comp_im_zero z

theorem comp_table_im_re (z : ℂ) : hiddenImProj (hiddenReProj z) = 0 :=
  hiddenImProj_comp_re_zero z

theorem comp_table_zero_absorbs (z : ℂ) :
    hiddenReProj 0 = 0 ∧ hiddenImProj 0 = 0 ∧
    (fun _ : ℂ => 0) (hiddenReProj z) = 0 ∧
    (fun _ : ℂ => 0) (hiddenImProj z) = 0 := by
  constructor
  · apply ℂ.ext <;> simp [hiddenReProj, realEmbed, reProj]
  · constructor
    · apply ℂ.ext <;> simp [hiddenImProj]
    · constructor <;> rfl

theorem projection_composition_semigroup (z : ℂ) :
    hiddenReProj (hiddenReProj z) = hiddenReProj z ∧
    hiddenImProj (hiddenImProj z) = hiddenImProj z ∧
    hiddenReProj (hiddenImProj z) = 0 ∧
    hiddenImProj (hiddenReProj z) = 0 := by
  constructor
  · exact comp_table_re_re z
  · constructor
    · exact comp_table_im_im z
    · constructor
      · exact comp_table_re_im z
      · exact comp_table_im_re z

theorem hiddenImProj_kernel_iff (z : ℂ) : hiddenImProj z = 0 ↔ z.im = 0 := by
  constructor
  · intro h
    have him := congrArg (fun w : ℂ => w.im) h
    simp [hiddenImProj] at him
    exact him
  · intro hzi
    apply ℂ.ext <;> simp [hiddenImProj, hzi]

theorem hproj_re_image (v : ℂ) : (∃ w : ℂ, hiddenReProj w = v) ↔ v.im = 0 := by
  constructor
  · intro h
    rcases h with ⟨w, hw⟩
    have him := congrArg (fun z : ℂ => z.im) hw
    simp [hiddenReProj, realEmbed, reProj] at him
    exact him.symm
  · intro hvi
    refine ⟨v, ?_⟩
    apply ℂ.ext <;> simp [hiddenReProj, realEmbed, reProj, hvi]

theorem hproj_re_not_injective : ¬ Function.Injective hiddenReProj := by
  intro h
  have h0 : hiddenReProj (0 : ℂ) = 0 := by apply ℂ.ext <;> simp [hiddenReProj, realEmbed, reProj]
  have hc : hiddenReProj cI = 0 := by apply ℂ.ext <;> simp [hiddenReProj, realEmbed, reProj]
  have heq : hiddenReProj (0 : ℂ) = hiddenReProj cI := by rw [h0, hc]
  have h01 : (0 : ℂ) = cI := h heq
  have him := congrArg (fun z : ℂ => z.im) h01
  simp at him

theorem hproj_re_not_bijective :
    ¬ (Function.Injective hiddenReProj ∧ Function.Surjective hiddenReProj) := by
  intro h
  exact hproj_re_not_injective h.1

theorem pvm_skeleton (z : ℂ) :
    hiddenReProj (hiddenReProj z) = hiddenReProj z ∧
    hiddenImProj (hiddenImProj z) = hiddenImProj z ∧
    hiddenReProj (hiddenImProj z) = 0 ∧
    hiddenImProj (hiddenReProj z) = 0 ∧
    hiddenReProj z + hiddenImProj z = z := by
  constructor
  · exact comp_table_re_re z
  · constructor
    · exact comp_table_im_im z
    · constructor
      · exact comp_table_re_im z
      · constructor
        · exact comp_table_im_re z
        · exact hiddenProj_complete z

theorem cI_sq_neg_one : cI * cI = -1 := by
  apply ℂ.ext <;> simp

def kernelLeak (k : KernelOf reProj) : Int := reProj (k.val * k.val)

theorem kernelLeak_i : kernelLeak ⟨cI, by simp [reProj]⟩ = -1 := by
  simp [kernelLeak, cI_sq_neg_one, reProj]

theorem kernel_mul_leaks_to_image :
    ∃ k : KernelOf reProj, reProj (k.val * k.val) ≠ 0 := by
  refine ⟨⟨cI, by simp [reProj]⟩, ?_⟩
  rw [cI_sq_neg_one]
  simp [reProj]

theorem kernel_pair_mul_leaks :
    ∃ k₁ k₂ : KernelOf reProj, reProj (k₁.val * k₂.val) ≠ 0 := by
  refine ⟨⟨cI, by simp [reProj]⟩, ⟨cI, by simp [reProj]⟩, ?_⟩
  rw [cI_sq_neg_one]
  simp [reProj]

theorem leak_product_in_image :
    ∃ k : KernelOf reProj, ∃ v : Int, reProj (k.val * k.val) = v ∧ v ≠ 0 := by
  refine ⟨⟨cI, by simp [reProj]⟩, -1, ?_⟩
  constructor
  · rw [cI_sq_neg_one]
    simp [reProj]
  · omega

def cKernelBiForm : BiForm ℂ cVecSpace :=
  { B := fun x y => x.im * y.im
  , add_left := by
      intro x y z
      simp [ℂ.add_im, Int.add_mul] <;> omega
  , add_right := by
      intro x y z
      simp [ℂ.add_im, Int.mul_add] <;> omega
  , sym := by
      intro x y
      simp [Int.mul_comm] <;> omega }

theorem kernelBiForm_quad (z : ℂ) : quadOfBiForm cKernelBiForm z = z.im * z.im := by
  simp [quadOfBiForm, cKernelBiForm]

theorem kernelBiForm_quad_kernel (k : KernelOf reProj) :
    quadOfBiForm cKernelBiForm k.val = kernelInvC k := by
  unfold kernelInvC
  simp [kernelBiForm_quad]

theorem kernelBiForm_unit_norm : cKernelBiForm.B cI cI = 1 := by
  simp [cKernelBiForm]

theorem kernelBiForm_nondegenerate (k : KernelOf reProj) :
    (∀ k' : KernelOf reProj, cKernelBiForm.B k.val k'.val = 0) → k.val = 0 := by
  intro h
  have hk' := h ⟨cI, by simp [reProj]⟩
  have him : k.val.im = 0 := by simpa [cKernelBiForm] using hk'
  have hre : k.val.re = 0 := k.property
  apply ℂ.ext
  · exact hre
  · exact him

end ProjectionPhysics
