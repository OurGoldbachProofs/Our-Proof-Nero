import Q484.CrystalFull.TransportIterated
import Q484.Crystal.TraceTransportTruncIntegral

namespace Q484.Crystal
open Polynomial
variable {S : Type*} [CommRing S] {I : Ideal S} (h : DividedPowers I)
    (z : S) {N : ℕ} (pos : 0 < N) (hN : (N:S) = 0)

private theorem transport_weight_factor (i j : ℕ) :
    (i+1+j).factorial / (i+1) = (i+1+j).choose j * i.factorial * j.factorial := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i)
  rw [Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))]
  have e := Nat.add_choose_mul_factorial_mul_factorial (i+1) j
  rw [Nat.factorial_succ i] at e
  exact e.symm.trans (by simp only [Nat.succ_eq_add_one]; ring)

include pos hN in
theorem transport_weight_trunc (i j : ℕ) (he : N ≤ i ∨ N ≤ j) :
    transportIterated h z (X^i) (X^j) = 0 := by
  have vanish (k : ℕ) (hk : N ≤ k) : (k.factorial:S) = 0 := by
    obtain ⟨a,e⟩ := Nat.dvd_factorial pos hk
    rw [e,Nat.cast_mul,hN,zero_mul]
  rw [transport_iterated_pow,pdWeighted_pow,transport_weight_factor,Nat.cast_mul,Nat.cast_mul]
  rcases he with e | e <;> simp [vanish _ e]

include pos hN in
theorem transport_iterated_trunc (A B : S[X]) :
    transportIterated h z (X^N*A) B = 0 ∧ transportIterated h z A (X^N*B) = 0 := by
  induction A using Polynomial.induction_on' with
  | add A C ha hc =>
    simp only [mul_add,map_add,LinearMap.add_apply,ha.1,ha.2,hc.1,hc.2,add_zero,and_self]
  | monomial i a =>
    induction B using Polynomial.induction_on' with
    | add B C hb hc =>
      simp only [mul_add,map_add,hb.1,hb.2,hc.1,hc.2,add_zero,and_self]
    | monomial j b =>
      simp only [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,mul_smul_comm,
        ← pow_add,map_smul,LinearMap.smul_apply]
      rw [transport_weight_trunc h z pos hN (N+i) j (Or.inl (by omega)),
        transport_weight_trunc h z pos hN i (N+j) (Or.inr (by omega))]
      simp

end Q484.Crystal

