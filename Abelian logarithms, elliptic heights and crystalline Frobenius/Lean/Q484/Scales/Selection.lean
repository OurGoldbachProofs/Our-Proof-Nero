import Q484.Scales.Assembly
import Q484.Scales.Supply
import Q484.Scales.Product

namespace Q484.Scales
open Filter Q484.Main Q484.Stopping

theorem stage_separation {d j n : ℕ} (hj : j < d) (hn : 204 ≤ n) :
    2 * stageError d n j * (2 * (stageSize d n j : ℝ)) * (2 * stageSize d n j) ≤ 1 := by
  let N := stageSize d n (j+1)
  have h : 204 ≤ N := hn.trans (stageSize_ge d n _ (by omega))
  have hN : (N : ℝ) ≤ (2:ℝ)^N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hexp : 3 + N*200 ≤ N^10 := by
    refine le_trans (b := N^2) ?_ (Nat.pow_le_pow_right (by omega) (by decide))
    nlinarith
  rw [stageSize_step n hj]
  change 2 * ((2:ℝ)^(N^10))⁻¹ * (2 * ((N^100:ℕ):ℝ)) * (2 * ((N^100:ℕ):ℝ)) ≤ 1
  push_cast
  calc
    _ = (2:ℝ)^3 * (N:ℝ)^200 / 2^(N^10) := by rw [div_eq_mul_inv]; ring
    _ ≤ (2:ℝ)^3 * ((2:ℝ)^N)^200 / 2^(N^10) := by gcongr
    _ ≤ 1 := by
      rw [← pow_mul, ← pow_add, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hexp

theorem select_prime {b : ℕ} (hb : 0 < b) (d w f p : ℕ) {ι : Type*} :
    ∀ᶠ r : ℕ in atTop, ∀ j < d, ∀ P : Finset ℕ,
      (∀ l ∈ P, window b r j ≤ l ∧ l ≤ 2 * window b r j) →
      count b r j ≤ P.card →
      let L := ∏ l ∈ P, l
      let m := stageSize d (level b d r) j
      degree b r j ≤ L ∧ L < 2 ^ (window b r j ^ 2) ∧
      ∀ labels : Finset ι, labels.card ≤ (2*L+1)^f → ∀ z : ι → ℂ,
      ∃ q : ℕ, q.Prime ∧ p < q ∧ (∀ l ∈ P, l < q) ∧
        m ≤ q * L ^ w ∧ q * L ^ w ≤ 2 * m ∧
        ∀ i ∈ labels, ∀ a : ℤ, ¬ (q : ℤ) ∣ a →
          stageError d (level b d r) j ≤ ‖(a : ℂ) / q + z i‖ := by
  filter_upwards [eventually_supply hb d w f p, (level_top b d).eventually
    (eventually_ge_atTop 204), eventually_ge_atTop 4] with r hs hr hr4
  intro j hj P hP ht L m
  have hy : 4 ≤ window b r j := by
    have hi : 1 ≤ 4*b*step b j := Nat.mul_pos (by omega) (step_pos hb j)
    exact hr4.trans (by simpa [window] using Nat.pow_le_pow_right (show 1 ≤ r by omega) hi)
  have hD : degree b r j ≤ L := pow_le_product (by omega) hP ht
  have hL : 0 < L := lt_of_lt_of_le (pow_pos (show 0 < window b r j by omega) _) hD
  have hu := product_lt_two_pow_sq hy hP
  obtain ⟨hmax, hc⟩ := hs j hj.le L hL hu.le m (stageSize_ge d _ j (by omega))
  refine ⟨hD, hu, ?_⟩
  intro labels hlabels z
  obtain ⟨q, hq, _, hp, hl, hm, hm', hz⟩ :=
    conditioning_choice labels z (stageError d (level b d r) j) m L w p (window b r j) ∅
      hL hmax (by simpa using hlabels.trans_lt hc) (by unfold stageError; positivity)
      (stage_separation hj hr)
  exact ⟨q, hq, hp, fun l h => hl l (hP l h).2, hm, hm', hz⟩

end Q484.Scales
