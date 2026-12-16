import Mathlib

namespace Q484.Tensor

-- Appendix A, lines 5040–5056. The five evaluations come from the
-- separating minor. R is an integer cutoff for the small evaluations.
private lemma sepSmallMultiple {v u : ℤ} (hd : v ∣ u) (hlt : |u| < |v|) :
    u = 0 := by
  by_contra hn
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    intro he
    simp [he, hk] at hn
  have hpos : 1 ≤ |k| := by
    have := abs_pos.mpr hk0
    omega
  rw [hk, abs_mul] at hlt
  exact (not_lt_of_ge (le_mul_of_one_le_right (abs_nonneg v) hpos)) hlt

private lemma sepReducedDvd {z H u t v : ℤ}
    (hz : z ≠ 0) (hv : z = (Int.gcd z (H+1) : ℤ) * v)
    (he : z * t = (H + 1 + z) * u) : v ∣ u := by
  have hg : (Int.gcd z (H+1) : ℤ) ≠ 0 := by
    intro h
    exact hz (hv.trans (by rw [h, zero_mul]))
  refine ⟨Int.gcdA z (H+1) * u + Int.gcdB z (H+1) * (t-u), ?_⟩
  apply mul_left_cancel₀ hg
  rw [← mul_assoc (Int.gcd z (H+1) : ℤ) v, ← hv, Int.gcd_eq_gcd_ab]
  linear_combination -Int.gcdB z (H+1) * he

theorem sepTailBound {z H R u₁ u₂ u₃ u₄ u₅ : ℤ}
    (hz : z ≠ 0) (h₂ : |u₂| ≤ R) (h₅ : |u₅| ≤ R) (h₄ : |u₄| < |H|)
    (hne : ¬ (u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ u₄ = 0 ∧ u₅ = 0))
    (he : z*u₁ = (H+1+z)*u₂) (hf : z*(H*u₃+u₄) = (H+1+z)*u₅) :
    ∃ a : ℕ, (a : ℤ) ∣ H+1 ∧ ∃ v : ℤ, z = (a : ℤ)*v ∧ |v| ≤ R := by
  obtain ⟨v, hv⟩ := Int.gcd_dvd_left z (H+1)
  refine ⟨_, Int.gcd_dvd_right z (H+1), v, hv, ?_⟩
  by_contra! hlarge
  have e₂ := sepSmallMultiple (sepReducedDvd hz hv he) (h₂.trans_lt hlarge)
  have e₅ := sepSmallMultiple (sepReducedDvd hz hv hf) (h₅.trans_lt hlarge)
  rw [e₂, mul_zero] at he
  rw [e₅, mul_zero] at hf
  have h := (mul_eq_zero.mp hf).resolve_left hz
  have e₄ := sepSmallMultiple (show H ∣ u₄ from ⟨-u₃, by linear_combination h⟩) h₄
  rw [e₄, add_zero] at h
  have hH : H ≠ 0 := by
    intro hh
    rw [hh, abs_zero] at h₄
    exact (abs_nonneg _).not_gt h₄
  exact hne ⟨(mul_eq_zero.mp he).resolve_left hz, e₂,
    (mul_eq_zero.mp h).resolve_left hH, e₄, e₅⟩

theorem sepTailCount (nodes : Finset ℤ) (R : ℕ) (divisors : Finset ℕ)
    (h : ∀ z ∈ nodes, ∃ a ∈ divisors, ∃ v : ℤ, z = (a : ℤ)*v ∧ |v| ≤ (R : ℤ)) :
    nodes.card ≤ divisors.card * (2*R+1) := by
  let pairs := divisors ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hs : nodes ⊆ pairs.image (fun p => (p.1 : ℤ)*p.2) := by
    intro z hz
    obtain ⟨a, ha, v, hv, hb⟩ := h z hz
    exact Finset.mem_image.mpr ⟨(a,v), Finset.mem_product.mpr
      ⟨ha, Finset.mem_Icc.mpr (abs_le.mp hb)⟩, hv.symm⟩
  apply (Finset.card_le_card hs).trans
  apply Finset.card_image_le.trans
  unfold pairs
  rw [Finset.card_product, Int.card_Icc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem sepTailPowCount (nodes : Finset ℤ) (R k : ℕ)
    (h : ∀ z ∈ nodes, ∃ a : ℕ, (a : ℤ) ∣ (2 : ℤ)^k ∧
      ∃ v : ℤ, z = (a : ℤ)*v ∧ |v| ≤ (R : ℤ)) :
    nodes.card ≤ (k+1) * (2*R+1) := by
  let divisors := (Finset.range (k+1)).image (fun i => (2 : ℕ)^i)
  have hc : divisors.card ≤ k+1 := by
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  refine (sepTailCount nodes R divisors ?_).trans (Nat.mul_le_mul_right _ hc)
  intro z hz
  obtain ⟨a, ha, hv⟩ := h z hz
  have hd : a ∣ (2 : ℕ)^k := by exact_mod_cast ha
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨a, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), he.symm⟩, hv⟩

end Q484.Tensor
