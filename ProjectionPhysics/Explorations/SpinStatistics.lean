namespace ProjectionPhysics

abbrev TwoSpin := Nat

def gluonSpin : TwoSpin := 2

def spinorSpin : TwoSpin := 1

def spinCombLow (a b : TwoSpin) : Nat := if a ≥ b then a - b else b - a

def InSpinCombination (j a b : TwoSpin) : Prop :=
  ∃ k : Nat, j = spinCombLow a b + 2 * k ∧ j ≤ a + b

def IsBosonic (j : TwoSpin) : Prop := ∃ r : Nat, j = 2 * r

def IsFermionic (j : TwoSpin) : Prop := ∃ r : Nat, j = 2 * r + 1

theorem gluon_spin_is_bosonic : IsBosonic gluonSpin := ⟨1, rfl⟩

theorem spinor_spin_is_fermionic : IsFermionic spinorSpin := ⟨0, rfl⟩

theorem spinCombLow_even {a b : TwoSpin} (ha : IsBosonic a) (hb : IsBosonic b) :
    IsBosonic (spinCombLow a b) := by
  rcases ha with ⟨ra, hra⟩
  rcases hb with ⟨rb, hrb⟩
  by_cases hab : a ≥ b
  · refine ⟨ra - rb, ?_⟩
    simp [spinCombLow, hab]
    rw [hra, hrb]
    rw [← Nat.mul_sub]
  · refine ⟨rb - ra, ?_⟩
    simp [spinCombLow, hab]
    rw [hra, hrb]
    rw [← Nat.mul_sub]

theorem even_combination_of_even {j a b : TwoSpin} (ha : IsBosonic a)
    (hb : IsBosonic b) (hj : InSpinCombination j a b) : IsBosonic j := by
  rcases hj with ⟨k, hjk, hle⟩
  rw [hjk]
  rcases spinCombLow_even ha hb with ⟨r, hr⟩
  refine ⟨r + k, ?_⟩
  rw [hr]
  rw [← Nat.mul_add]

theorem pure_boson_combination_is_bosonic {j a b : TwoSpin} (ha : IsBosonic a)
    (hb : IsBosonic b) (hj : InSpinCombination j a b) : IsBosonic j :=
  even_combination_of_even ha hb hj

theorem triplet_gluon_combination_is_bosonic :
    ∀ j : TwoSpin,
      (∃ j₁ : TwoSpin, InSpinCombination j₁ gluonSpin gluonSpin ∧
        InSpinCombination j j₁ gluonSpin) → IsBosonic j := by
  intro j ⟨j₁, hj₁, hjj₁⟩
  have hj₁_bos : IsBosonic j₁ :=
    even_combination_of_even gluon_spin_is_bosonic gluon_spin_is_bosonic hj₁
  exact even_combination_of_even hj₁_bos gluon_spin_is_bosonic hjj₁

theorem gluon_spinor_channel_yields_fermion :
    ∃ j : TwoSpin, InSpinCombination j gluonSpin spinorSpin ∧ IsFermionic j := by
  refine ⟨1, ?_, ?_⟩
  · refine ⟨0, ?_, ?_⟩
    · simp [spinCombLow, gluonSpin, spinorSpin]
    · decide
  · exact spinor_spin_is_fermionic

theorem bosonic_not_fermionic {j : TwoSpin} (hb : IsBosonic j) (hf : IsFermionic j) :
    False := by
  rcases hb with ⟨r, hr⟩
  rcases hf with ⟨r', hr'⟩

  have hrr : 2 * r = 2 * r' + 1 := by
    calc
      2 * r = j := hr.symm
      _ = 2 * r' + 1 := hr'
  have hcong : (2 * r) % 2 = (2 * r' + 1) % 2 := congrArg (fun n => n % 2) hrr
  have hleft : (2 * r) % 2 = 0 := by rw [Nat.mul_mod_right]
  have hright : (2 * r' + 1) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  rw [hleft, hright] at hcong
  omega

theorem even_of_not_fermionic (n : TwoSpin) (hn : ¬ IsFermionic n) : IsBosonic n := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · refine ⟨n / 2, ?_⟩
    have hdiv : n / 2 * 2 + n % 2 = n := Nat.div_add_mod' n 2
    rw [h0] at hdiv
    calc
      n = n / 2 * 2 + 0 := hdiv.symm
      _ = 2 * (n / 2) := by rw [Nat.mul_comm]; simp
  · exfalso
    exact hn ⟨n / 2, by
      have hdiv : n / 2 * 2 + n % 2 = n := Nat.div_add_mod' n 2
      rw [h1] at hdiv
      calc
        n = n / 2 * 2 + 1 := hdiv.symm
        _ = 2 * (n / 2) + 1 := by rw [Nat.mul_comm]⟩

theorem fermion_requires_half_integer_participant {a b j : TwoSpin}
    (hj : InSpinCombination j a b) (hjf : IsFermionic j) :
    IsFermionic a ∨ IsFermionic b := by
  by_cases hfa : IsFermionic a
  · exact Or.inl hfa
  · by_cases hfb : IsFermionic b
    · exact Or.inr hfb
    · exfalso
      have hae : IsBosonic a := even_of_not_fermionic a hfa
      have hbe : IsBosonic b := even_of_not_fermionic b hfb
      have hje : IsBosonic j := even_combination_of_even hae hbe hj
      exact bosonic_not_fermionic hje hjf

theorem pure_glueball_is_never_fermionic :
    ∀ j : TwoSpin,
      (∃ j₁ : TwoSpin, InSpinCombination j₁ gluonSpin gluonSpin ∧
        InSpinCombination j j₁ gluonSpin) → IsFermionic j → False := by
  intro j hj hjf
  exact bosonic_not_fermionic (triplet_gluon_combination_is_bosonic j hj) hjf

theorem gluon_spinor_channels :
    ∀ j : TwoSpin, InSpinCombination j gluonSpin spinorSpin → j = 1 ∨ j = 3 := by
  intro j hj
  rcases hj with ⟨k, hjk, hle⟩
  simp [spinCombLow, gluonSpin, spinorSpin] at hjk hle
  have hle' : 1 + 2 * k ≤ 3 := by
    rw [← hjk]
    exact hle
  have hkle : k ≤ 1 := by omega
  by_cases hk : k = 0
  · left
    rw [hk] at hjk
    omega
  · right
    have hk1 : k = 1 := by omega
    rw [hk1] at hjk
    omega

theorem gluon_spinor_two_channels :
    ∃ j₁ j₂ : TwoSpin, j₁ ≠ j₂ ∧ InSpinCombination j₁ gluonSpin spinorSpin ∧
      InSpinCombination j₂ gluonSpin spinorSpin := by
  refine ⟨1, 3, ?_, ?_, ?_⟩
  · decide
  · refine ⟨0, ?_, ?_⟩
    · simp [spinCombLow, gluonSpin, spinorSpin]
    · decide
  · refine ⟨1, ?_, ?_⟩
    · simp [spinCombLow, gluonSpin, spinorSpin]
    · decide

theorem hybrid_split_magnitude : 3 - 1 = 2 := rfl

theorem three_halves_heavier_than_half : 1 < 3 := by decide

theorem hybrid_anchor_ratio : 3 = 3 * 1 := rfl

end ProjectionPhysics
