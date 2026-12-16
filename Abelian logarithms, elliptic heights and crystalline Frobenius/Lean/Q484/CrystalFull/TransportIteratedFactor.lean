import Q484.CrystalFull.TransportIterated
import Q484.Crystal.KahlerBasePD

namespace Q484.Crystal
open Polynomial
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal S} (h : DividedPowers I) {z : S}
    (D : Derivation R S S)

theorem transport_iterated_factor (hz : z ∈ I) (n i : ℕ) :
    (((n+1+i).factorial / (n+1) : ℕ) : S) * h.dpow (n+1+i) z =
      (n.factorial:S) * z^i * h.dpow (n+1) z := by
  have div (k : ℕ) : (n+1)*((n+1+k).factorial / (n+1)) = (n+1+k).factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))
  induction i with
  | zero =>
    have e : (n+1).factorial / (n+1) = n.factorial := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
      simpa only [Nat.add_zero] using (div 0).trans (Nat.factorial_succ n)
    simp [e]
  | succ i ih =>
    have e : (n+1+i.succ).factorial / (n+1) =
        (n+1+i+1)*((n+1+i).factorial / (n+1)) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
      rw [div,mul_left_comm,div,Nat.add_succ,Nat.factorial_succ]
    have m := h.mul_dpow (m := 1) (n := n+1+i) hz
    rw [h.dpow_one hz,Nat.add_comm 1 (n+1+i),Nat.choose_one_right] at m
    rw [e,Nat.cast_mul,Nat.add_succ,pow_succ]
    linear_combination z * ih - ((((n+1+i).factorial / (n+1) : ℕ) : S)) * m

theorem transport_iterated_power_deriv (hz : z ∈ I)
    (hc : compatiblePD R h z) (n i : ℕ) :
    D (transportIterated h z (X^n) (X^i)) =
      pdAtZero h z (X^n) * (X^i : S[X]).eval z * D z := by
  have e := congrArg D.liftKaehlerDifferential (hc (n+1+i))
  rw [D.liftKaehlerDifferential_comp_D,map_smul,D.liftKaehlerDifferential_comp_D,
    smul_eq_mul] at e
  have dn (k : ℕ) : D (k:S) = 0 := by
    rw [← map_natCast (algebraMap R S),Derivation.map_algebraMap]
  rw [transport_iterated_pow,pdWeighted_pow,Derivation.leibniz,e,dn,
    smul_zero,add_zero,smul_eq_mul,← mul_assoc,transport_iterated_factor h hz,
    pdAtZero_pow,eval_pow,eval_X]
  ring

end Q484.Crystal


