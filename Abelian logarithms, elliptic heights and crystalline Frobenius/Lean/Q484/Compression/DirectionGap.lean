import Mathlib

namespace Q484.Compression

private theorem gap_incompatible {a b : ℂ} {δ ε : ℝ}
    (hd : 0 < δ) (he : 0 < ε) (hb : ε ≤ ‖b‖)
    {s t : ℕ} (hst : s < t)
    (hs : ‖a + s * (δ : ℂ) * b‖ < δ * ε / 3)
    (ht : ‖a + t * (δ : ℂ) * b‖ < δ * ε / 3) : False := by
  have h1 : (s : ℝ) + 1 ≤ t := by exact_mod_cast (show s + 1 ≤ t from hst)
  have h2 : 1 ≤ ‖(t : ℂ) - (s : ℂ)‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (by linarith : (1 : ℝ) ≤ (t : ℝ) - s) (le_abs_self _)
  have h := norm_sub_le (a + t * (δ : ℂ) * b) (a + s * (δ : ℂ) * b)
  rw [show a + t * (δ : ℂ) * b - (a + s * (δ : ℂ) * b) =
    ((t : ℂ) - s) * ((δ : ℂ) * b) by ring, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at h
  have hl := mul_le_mul h2 (mul_le_mul_of_nonneg_left hb hd.le)
    (mul_pos hd he).le (norm_nonneg _)
  linarith [mul_pos hd he]

/-- Each obstacle is a difference of two evaluations. One common integer
works for an arbitrary finite family, including families from several blocks. -/
theorem direction_gap {ι : Type*} (pairs : Finset ι) (a b : ι → ℂ)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) (hb : ∀ i ∈ pairs, ε ≤ ‖b i‖) :
    ∃ t : ℕ, t ≤ pairs.card ∧ ∀ i ∈ pairs,
      δ * ε / 3 ≤ ‖a i + t * (δ : ℂ) * b i‖ := by
  classical
  let bad := fun i => (Finset.range (pairs.card + 1)).filter
    (fun t : ℕ => ‖a i + t * (δ : ℂ) * b i‖ < δ * ε / 3)
  have hcard : (pairs.biUnion bad).card ≤ pairs.card := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ pairs, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.card_le_one.mpr
        intro s hs t ht
        have hs' := (Finset.mem_filter.mp hs).2
        have ht' := (Finset.mem_filter.mp ht).2
        rcases lt_trichotomy s t with h | h | h
        · exact (gap_incompatible hd he (hb i hi) h hs' ht').elim
        · exact h
        · exact (gap_incompatible hd he (hb i hi) h ht' hs').elim
      _ = pairs.card := by simp
  by_contra! h
  have hsub : Finset.range (pairs.card + 1) ⊆ pairs.biUnion bad := by
    intro t ht
    obtain ⟨i, hi, hit⟩ := h t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨ht, hit⟩⟩
  have hc := (Finset.card_le_card hsub).trans hcard
  rw [Finset.card_range] at hc
  omega

theorem direction_pair_gap {ι : Type*} (pairs : Finset (ι × ι)) (u v : ι → ℂ)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε)
    (hv : ∀ p ∈ pairs, ε ≤ ‖v p.1 - v p.2‖) :
    ∃ t : ℕ, t ≤ pairs.card ∧ ∀ p ∈ pairs, δ * ε / 3 ≤
      ‖(u p.1 + t * (δ : ℂ) * v p.1) - (u p.2 + t * (δ : ℂ) * v p.2)‖ := by
  obtain ⟨t, ht, h⟩ := direction_gap pairs (fun p => u p.1 - u p.2)
    (fun p => v p.1 - v p.2) hd he hv
  refine ⟨t, ht, fun p hp => ?_⟩
  rw [show (u p.1 + t * (δ : ℂ) * v p.1) - (u p.2 + t * (δ : ℂ) * v p.2) =
    (u p.1 - u p.2) + t * (δ : ℂ) * (v p.1 - v p.2) by ring]
  exact h p hp

end Q484.Compression
