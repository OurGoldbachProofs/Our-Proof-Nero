import Q484.Stopping.Integral
import Q484.Criterion.Prime

namespace Q484.Stopping

/-- L1225–1234. A single prime works before the complements are chosen.
Evaluation is normalized by the distinguished coordinate. -/
theorem prime_separation {V ι κ : Type*} [AddCommGroup V] [DecidableEq ι]
    (e : ι → V) (i₀ : ι) (E : V →ₗ[ℤ] ℤ)
    (hE : ∀ i, E (e i) = if i = i₀ then 1 else 0)
    (pool : Finset ℕ) (labels : Finset κ) (g : κ → V →ₗ[ℤ] ℤ)
    (s : Finset ℤ) (L : ℤ) (hL : L = ∏ l ∈ s, l)
    (hpos : ∀ l ∈ s, 0 < l)
    (hp : Set.Pairwise (↑s : Set ℤ) (fun a b => IsCoprime a b))
    (hg : ∀ a ∈ labels, g a (e i₀) = 0 ∧ ∀ i, |g a (e i)| < L)
    (hq : ∀ q ∈ pool, Nat.Prime q)
    (hcop : ∀ q ∈ pool, ∀ l ∈ s, IsCoprime l (q : ℤ))
    (ε : ℝ) (hscale : ∀ q ∈ pool, ∀ r ∈ pool, q ≠ r → 2 * ε * q * r ≤ 1)
    (hcard : labels.card < pool.card)
    (W : Submodule ℤ V) (ev : (V →ₗ[ℤ] ℤ) →ₗ[ℤ] ℂ) (hev : ev E = 1)
    (hstop : ∀ F : V →ₗ[ℤ] ℤ, (∀ i, |F (e i)| < L) → ‖ev F‖ < ε → ∀ v ∈ W, F v = 0) :
    ∃ q ∈ pool, ∀ C : ℤ → Submodule ℤ V,
      (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, W ⊔ C l = ⊤) →
      ∀ a ∈ labels, ∀ j N : ℤ, |j| < (q : ℤ) * L → N ≠ 0 →
      ∀ D : V →ₗ[ℤ] ℤ, (∃ i, D (e i) ≠ 0) →
      (∀ v, (q : ℤ) * L * D v = N * (j * E v + (q : ℤ) * g a v)) →
      (∀ v, (q : ℤ) ∣ E v → (∀ l ∈ s, v ∈ C l) → N ∣ D v) →
      ε ≤ ‖(j : ℂ) / q + ev (g a)‖ := by
  obtain ⟨q,hqp,havoid⟩ := Q484.Criterion.exists_avoiding_prime pool labels
    (fun a => ev (g a)) ε hq hscale hcard
  refine ⟨q,hqp,?_⟩
  intro C hc hsum a ha j N hj hN D hne hD ht
  by_cases hd : (q : ℤ) ∣ j
  · obtain ⟨b, rfl⟩ := hd
    have hqz : (0 : ℤ) < q := by exact_mod_cast (hq q hqp).pos
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (hq q hqp).ne_zero
    let F := b • E + g a
    have hF : ∀ v, F v = b * E v + g a v := by
      intro v
      simp [F, zsmul_eq_mul]
    have hb : ∀ i, |F (e i)| < L := by
      intro i
      rw [hF, hE]
      by_cases hi : i = i₀
      · subst i
        rw [if_pos rfl, mul_one, (hg a ha).1, add_zero]
        rw [abs_mul, abs_of_pos hqz] at hj
        exact lt_of_mul_lt_mul_left hj hqz.le
      · rw [if_neg hi, mul_zero, zero_add]
        exact (hg a ha).2 i
    by_contra! hsmall
    have hs : ‖ev F‖ < ε := by
      rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hqc] at hsmall
      simpa only [F, map_add, map_smul, hev, zsmul_eq_mul, mul_one] using hsmall
    have hd' : ∀ v, L * D v = N * F v := by
      intro v
      apply mul_left_cancel₀ hqz.ne'
      rw [← mul_assoc, hD, hF]
      ring
    subst L
    have hz := integral_frequency_zero s C W e E D F q N hN hpos hp
      (hcop q hqp) hc hsum (hstop F hb hs) hd' ht hb
    obtain ⟨i, hi⟩ := hne
    have he : F (e i) = 0 := congrFun hz i
    have hzero := hd' (e i)
    rw [he, mul_zero] at hzero
    exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun l hl => (hpos l hl).ne')) hi) hzero
  · exact havoid a ha j hd

end Q484.Stopping
