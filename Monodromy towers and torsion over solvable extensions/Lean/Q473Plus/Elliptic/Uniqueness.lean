import Mathlib

namespace Q473Plus.Elliptic
open Filter

theorem correction_unique {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (f b c : ℕ → F) (r s : F) {q : ℕ} (hq : 0 < q)
    (hb : Function.Periodic b 2) (hc : Function.Periodic c q)
    (h : ∀ᶠ n in atTop, f n = r * 2^n + b n)
    (g : ∀ᶠ n in atTop, f n = s * 2^n + c n) :
    r = s ∧ b = c ∧ Function.Periodic c 2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and g)
  have eq (n : ℕ) (hn : N ≤ n) : r * 2^n + b n = s * 2^n + c n :=
    (hN n hn).1.symm.trans (hN n hn).2
  have pb (n k : ℕ) : b (n+k*(2*q)) = b n := by
    rw [show k*(2*q) = k*q*2 by ring]
    exact hb.nat_mul (k*q) n
  have pc (n k : ℕ) : c (n+k*(2*q)) = c n := by
    rw [← Nat.mul_assoc]
    exact hc.nat_mul (k*2) n
  have e := eq (N+1*(2*q)) (by omega)
  rw [pb,pc] at e
  have rs : r = s := by
    have hne : (2 : F)^N ≠ 2^(N+1*(2*q)) :=
      (pow_right_strictMono₀ (by norm_num : (1 : F) < 2) (show N < N+1*(2*q) by omega)).ne
    have hz : (r-s) * (2^N - 2^(N+1*(2*q))) = 0 := by
      linear_combination eq N le_rfl - e
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne))
  subst s
  have bc : b = c := by
    funext n
    have he := eq (n+N*(2*q)) (by have := Nat.le_mul_of_pos_right N (show 0 < 2*q by omega); omega)
    rw [pb,pc] at he
    exact add_left_cancel he
  exact ⟨rfl,bc,bc ▸ hb⟩

end Q473Plus.Elliptic
