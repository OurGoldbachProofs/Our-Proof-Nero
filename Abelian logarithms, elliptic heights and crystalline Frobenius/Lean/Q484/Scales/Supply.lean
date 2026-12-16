import Q484.Scales.Quotient
import Q484.Scales.PrimeEstimate
import Q484.Stopping.PrimeSupply
import Q484.Stopping.Choice

namespace Q484.Scales
open Filter Finset Q484.Stopping

theorem eventually_supply {b : ℕ} (hb : 0 < b) (d w f p : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ j ≤ d, ∀ L : ℕ, 0 < L → L ≤ 2 ^ (window b r j ^ 2) →
      ∀ m : ℕ, level b d r ≤ m →
        max p (2 * window b r j) * L ^ w ≤ m ∧
        (2*L+1)^f < ((Ioc (m/L^w) (2*m/L^w)).filter Nat.Prime).card := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_prime_estimate
  filter_upwards [eventually_window_label_quotient hb d w f, eventually_ge_atTop 512,
    eventually_ge_atTop N, eventually_ge_atTop p] with r hq hr hn hp
  intro j hj L hL hu m hm
  have h := hq j hj L hL hu m hm
  have hy : r ≤ window b r j := by
    have hi : 1 ≤ 4*b*step b j := Nat.mul_pos (by omega) (step_pos hb j)
    simpa [window] using Nat.pow_le_pow_right (show 1 ≤ r by omega) hi
  have hsq : 2 * window b r j ≤ window b r j ^ 2 := by
    nlinarith [show 2 ≤ window b r j by omega]
  have hx : 2 * window b r j ≤ m / L^w := by
    exact hsq.trans ((Nat.lt_two_pow_self (n := window b r j ^ 2)).le.trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans h))
  have hk : ((2*L+1)^f)^2 ≤ m / L^w :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans h
  have hd := pow_pos hL w
  exact ⟨(Nat.le_div_iff_mul_le hd).mp (max_le (by omega) hx),
    conditioning_supply _ _ _ hd (by omega) (hN _ (by omega) _ hk)⟩

end Q484.Scales
