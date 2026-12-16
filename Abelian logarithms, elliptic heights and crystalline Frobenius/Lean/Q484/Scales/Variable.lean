import Q484.Scales.Selection
import Q484.Scales.PrimeSet

namespace Q484.Scales
open Filter Q484.Main

theorem select_variable {b d : ℕ} (hb : 0 < b) (f p : ℕ) {ι : Type*}
    {j w : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d) (hw : ∀ᶠ r in atTop, w r ≤ d)
    {c : ℝ} (hc : 0 < c) (P : ℕ → Finset ℕ)
    (hP : ∀ᶠ r in atTop, (∀ l ∈ P r, window b r (j r) ≤ l ∧
      l ≤ 2 * window b r (j r)) ∧ (∀ l ∈ P r, Nat.Prime l) ∧
      c * (((Finset.Ioc (window b r (j r)) (2 * window b r (j r))).filter
        Nat.Prime).card : ℝ) ≤ ((P r).card : ℝ)) :
    ∀ᶠ r in atTop,
      let L := ∏ l ∈ P r, l
      let m := stageSize d (level b d r) (j r)
      degree b r (j r) ≤ L ∧ L < 2 ^ (window b r (j r) ^ 2) ∧
      ∀ labels : Finset ι, labels.card ≤ (2*L+1)^f → ∀ z : ι → ℂ,
      ∃ q : ℕ, q.Prime ∧ p < q ∧ (∀ l ∈ P r, l < q) ∧
        m ≤ q * L ^ w r ∧ q * L ^ w r ≤ 2 * m ∧
        ∀ i ∈ labels, ∀ a : ℤ, ¬ (q : ℤ) ∣ a →
          stageError d (level b d r) (j r) ≤ ‖(a : ℂ) / q + z i‖ := by
  have h := eventually_all.mpr (fun u : Fin (d+1) => select_prime (ι := ι) hb d u.val f p)
  filter_upwards [h, hj, hw, hP, eventually_prime_set hb hj hc P hP] with r hs hr hu hp hcard
  exact hs ⟨w r, Nat.lt_succ_of_le hu⟩ _ hr (P r) hp.1 (by have := hcard.1; omega)

end Q484.Scales
