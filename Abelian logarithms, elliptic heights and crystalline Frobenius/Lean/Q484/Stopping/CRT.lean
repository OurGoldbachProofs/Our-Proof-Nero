import Mathlib

namespace Q484.Stopping

variable {L : Type*} [AddCommGroup L]

private theorem crt_pair (H K : AddSubgroup L)
    (h : H.index.Coprime K.index) (a : H.index ≠ 0) (b : K.index ≠ 0) :
    (H ⊓ K).index = H.index * K.index := by
  apply le_antisymm (AddSubgroup.index_inf_le (H := H) (K := K))
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (AddSubgroup.index_inf_ne_zero a b))
    (h.mul_dvd_of_dvd_of_dvd (AddSubgroup.index_dvd_of_le inf_le_left)
      (AddSubgroup.index_dvd_of_le inf_le_right))

private theorem crt_prime_prod {r : ℕ} (hr : r.Prime) (s : Finset ℕ)
    (hs : ∀ l ∈ s, Nat.Prime l) (hn : r ∉ s) :
    r.Coprime (∏ l ∈ s, l) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert l s hl ih =>
    rw [Finset.prod_insert hl]
    simp only [Finset.mem_insert, not_or] at hn
    exact ((Nat.coprime_primes hr (hs l (by simp))).mpr hn.1).mul_right
      (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)) hn.2)

theorem crt_many (s : Finset ℕ) (w : ℕ) (H : ℕ → AddSubgroup L)
    (hs : ∀ l ∈ s, Nat.Prime l) (hi : ∀ l ∈ s, (H l).index = l ^ w) :
    (s.inf H).index = (∏ l ∈ s, l) ^ w := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert l s hl ih =>
    have hp := hs l (by simp)
    have ht : ∀ i ∈ s, Nat.Prime i := fun i h => hs i (Finset.mem_insert_of_mem h)
    have he := ih ht (fun i h => hi i (Finset.mem_insert_of_mem h))
    have hz : (∏ i ∈ s, i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i h => (ht i h).ne_zero)
    rw [Finset.inf_insert, Finset.prod_insert hl, mul_pow, crt_pair,
      hi l (by simp), he]
    · rw [hi l (by simp), he]
      exact ((crt_prime_prod hp s ht hl).pow_left w).pow_right w
    · rw [hi l (by simp)]
      exact pow_ne_zero _ hp.ne_zero
    · rw [he]
      exact pow_ne_zero _ hz

/-- L1222. Local maps are reduction followed by projection along each complement.
The distinguished coordinate is reduced modulo q. -/
theorem stopping_crt_index (s : Finset ℕ) (w p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hnp : p ∉ s) (hnq : q ∉ s)
    (hs : ∀ l ∈ s, Nat.Prime l)
    (e : L →+ ZMod q) (he : Function.Surjective e)
    (f : ∀ l : ℕ, L →+ (Fin w → ZMod l)) (hf : ∀ l ∈ s, Function.Surjective (f l)) :
    (e.ker ⊓ s.inf (fun l => (f l).ker)).index = q * (∏ l ∈ s, l) ^ w ∧
      ¬ p ∣ q * (∏ l ∈ s, l) ^ w := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have ha : e.ker.index = q := by
    rw [AddSubgroup.index_ker, e.range_eq_top_of_surjective he, AddSubgroup.card_top,
      Nat.card_eq_fintype_card, ZMod.card]
  have hb := crt_many s w (fun l => (f l).ker) hs (by
    intro l hl
    haveI : NeZero l := ⟨(hs l hl).ne_zero⟩
    rw [AddSubgroup.index_ker, (f l).range_eq_top_of_surjective (hf l hl),
      AddSubgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card])
  constructor
  · rw [crt_pair, ha, hb]
    · rw [ha, hb]
      exact (crt_prime_prod hq s hs hnq).pow_right w
    · rw [ha]
      exact hq.ne_zero
    · rw [hb]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l hl => (hs l hl).ne_zero)
  · exact hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hpq).mul_right
      ((crt_prime_prod hp s hs hnp).pow_right w))

end Q484.Stopping

