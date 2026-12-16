import Q473Plus.ZeroSlope

namespace Q473Plus
open Filter
variable {X : Type*} [AddCommGroup X] (F : ℕ → AddSubgroup X)

theorem zero_of_stable (stable : ∃ n, ∀ k ≥ n, F k = F n)
    {N : Type} [Fintype N] {p q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (a : ℕ → N → ℕ) (b : N → ℕ → ℚ) (r : N → ℚ) (pos : ∀ j, 0 ≤ r j)
    (per : ∀ j, Function.Periodic (b j) q)
    (law : ∀ᶠ h in atTop, Nonempty (F h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
        ∀ j, (a h j : ℚ) = r j * 2^h + b j h) :
    ∀ j, r j = 0 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn⟩ := stable
  obtain ⟨m,hm⟩ := eventually_atTop.1 law
  let k := max m n
  have card (l : ℕ) (hl : k ≤ l) : Nat.card (F n) = p ^ (∑ j, a l j) := by
    obtain ⟨e⟩ := (hm l ((le_max_left _ _).trans hl)).1
    rw [← hn l ((le_max_right _ _).trans hl), Nat.card_congr e.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_pi]
    simp [ZMod.card, Finset.prod_pow_eq_pow_sum]
  have h := (card k le_rfl).symm.trans (card (k+q) (Nat.le_add_right _ _))
  have he := (pow_right_strictMono₀ hp.one_lt).injective h
  have ht : (∑ j, (a k j : ℚ)) = ∑ j, (a (k+q) j : ℚ) := by exact_mod_cast he
  have e1 := (hm k (le_max_left _ _)).2
  have e2 := (hm (k+q) ((le_max_left m n).trans (Nat.le_add_right _ _))).2
  simp only [e1,e2,fun j => per j k,Finset.sum_add_distrib,← Finset.sum_mul] at ht
  have ne : (2:ℚ)^k ≠ 2^(k+q) :=
    (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2) (Nat.lt_add_of_pos_right hq)).ne
  have hz : (∑ j, r j) = 0 := by
    by_contra hne
    exact ne (mul_left_cancel₀ hne (add_right_cancel ht))
  exact fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => pos x)).mp hz j (Finset.mem_univ j)
end Q473Plus
