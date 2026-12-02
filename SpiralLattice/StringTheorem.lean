import SpiralLattice.Gauss

namespace SpiralLattice

variable {V : Type} [DecidableEq V]

theorem link_net_le (S : V → Bool) (l : Link V) :
    l.flux * (ind S l.tail - ind S l.head) ≤
      (l.flux.natAbs : Int) * (if crosses S l then 1 else 0) := by
  unfold ind crosses
  by_cases a : S l.tail <;> by_cases b : S l.head <;> simp [a, b] <;> omega

theorem netOut_le (c : List (Link V)) (S : V → Bool) :
    netOut c S ≤ sumL (fun l => (l.flux.natAbs : Int) * (if crosses S l then 1 else 0)) c :=
  sumL_le (fun l _ => link_net_le S l)

theorem cut_bound (c : List (Link V)) (Ss : List (V → Bool))
    (hnet : ∀ S ∈ Ss, netOut c S = 1)
    (hdisj : ∀ l ∈ c, (Ss.filter (fun S => crosses S l)).length ≤ 1) :
    (Ss.length : Int) ≤ absFlux c := by
  have h1 : (Ss.length : Int) = sumL (fun S => netOut c S) Ss := by
    rw [sumL_congr (fun S hS => hnet S hS), sumL_const_one]
  have h2 : sumL (fun S => netOut c S) Ss ≤
      sumL (fun S => sumL (fun l => (l.flux.natAbs : Int) * (if crosses S l then 1 else 0)) c) Ss :=
    sumL_le (fun S _ => netOut_le c S)
  rw [sumL_comm] at h2
  have h3 : ∀ l ∈ c,
      sumL (fun S => (l.flux.natAbs : Int) * (if crosses S l then 1 else 0)) Ss
        ≤ (l.flux.natAbs : Int) := by
    intro l hl
    rw [sumL_mul_left, sumL_ite_one_eq_length]
    have := hdisj l hl
    have h0 : (0 : Int) ≤ (l.flux.natAbs : Int) := by omega
    have : ((Ss.filter (fun S => crosses S l)).length : Int) ≤ 1 := by exact_mod_cast this
    calc (l.flux.natAbs : Int) * ((Ss.filter (fun S => crosses S l)).length : Int)
        ≤ (l.flux.natAbs : Int) * 1 := Int.mul_le_mul_of_nonneg_left this h0
      _ = (l.flux.natAbs : Int) := by omega
  have h4 := sumL_le h3
  unfold absFlux
  omega

theorem cut_bound_energy (c : List (Link V)) (Ss : List (V → Bool))
    (hnet : ∀ S ∈ Ss, netOut c S = 1)
    (hdisj : ∀ l ∈ c, (Ss.filter (fun S => crosses S l)).length ≤ 1) :
    (Ss.length : Int) ≤ energy c :=
  Int.le_trans (cut_bound c Ss hnet hdisj) (absFlux_le_energy c)

end SpiralLattice
