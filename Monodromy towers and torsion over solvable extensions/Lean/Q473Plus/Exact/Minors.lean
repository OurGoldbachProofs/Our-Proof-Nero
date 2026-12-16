import Mathlib

namespace Q473Plus.Exact
open Filter

theorem compareExponents {r s : ℚ} (h : r < s) (a b : ℚ) :
    ∀ᶠ n : ℕ in atTop, r*2^n + a < s*2^n + b := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((a-b)/(s-r))
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hn' : n < 2^n := by
    clear hn
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  have hpow : (N:ℚ) ≤ 2^n := by exact_mod_cast hn.trans hn'.le
  have := (div_lt_iff₀ (sub_pos.mpr h)).mp (hN.trans_le hpow)
  linarith

theorem leastExponent {I : Type*} (t : Finset I) (ht : t.Nonempty) (r a : I → ℚ) :
    ∃ i ∈ t, (∀ j ∈ t, r i ≤ r j) ∧
      ∀ᶠ n : ℕ in atTop, ∀ j ∈ t, r i*2^n + a i ≤ r j*2^n + a j := by
  classical
  obtain ⟨k,hk,hmin⟩ := t.exists_min_image r ht
  obtain ⟨i,hi,hbest⟩ := (t.filter fun j => r j = r k).exists_min_image a
    ⟨k, Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨hit,hir⟩ := Finset.mem_filter.mp hi
  refine ⟨i,hit,fun j hj => hir.trans_le (hmin j hj), ?_⟩
  apply (eventually_all_finset t).mpr
  intro j hj
  rcases (hmin j hj).eq_or_lt with h | h
  · have ha := hbest j (Finset.mem_filter.mpr ⟨hj,h.symm⟩)
    exact Eventually.of_forall fun n => by rw [hir,h]; exact add_le_add_right ha _
  · exact (compareExponents (hir.trans_lt h) (a i) (a j)).mono fun _ hn => hn.le

theorem leadingTerm {K I : Type*} [AddCommMonoid K] (v : K → ℚ)
    (ultra : ∀ x y : K, x ≠ 0 → y ≠ 0 → v x < v y → x+y ≠ 0 ∧ v (x+y) = v x)
    (f : I → K) (t : Finset I) (x : K) (hx : x ≠ 0)
    (h : ∀ j ∈ t, f j ≠ 0 ∧ v x < v (f j)) :
    x + ∑ j ∈ t, f j ≠ 0 ∧ v (x + ∑ j ∈ t, f j) = v x := by
  classical
  induction t using Finset.induction_on generalizing x with
  | empty => simpa using hx
  | @insert i t hi ih =>
    obtain ⟨hne,hlt⟩ := h i (by simp)
    obtain ⟨hn,hv⟩ := ultra x (f i) hx hne hlt
    rw [Finset.sum_insert hi, ← add_assoc]
    have rest := ih (x+f i) hn (fun j hj => by rw [hv]; exact h j (by simp [hj]))
    exact ⟨rest.1,rest.2.trans hv⟩

/-- Index the surviving terms of one minor by their distinct slopes. -/
theorem valuationOfMinor {K : Type*} [AddCommMonoid K] (v : K → ℚ)
    (ultra : ∀ x y : K, x ≠ 0 → y ≠ 0 → v x < v y → x+y ≠ 0 ∧ v (x+y) = v x)
    (t : Finset ℚ) (ht : t.Nonempty) (f : ℕ → ℚ → K) (a : ℚ → ℚ)
    (terms : ∀ᶠ n : ℕ in atTop, ∀ r ∈ t, f n r ≠ 0 ∧ v (f n r) = r*2^n + a r) :
    ∀ᶠ n : ℕ in atTop, (∑ r ∈ t, f n r) ≠ 0 ∧
      v (∑ r ∈ t, f n r) = t.min' ht * 2^n + a (t.min' ht) := by
  let r := t.min' ht
  have hr : r ∈ t := t.min'_mem ht
  have smaller : ∀ᶠ n : ℕ in atTop, ∀ s ∈ t.erase r, r*2^n + a r < s*2^n + a s := by
    apply (eventually_all_finset _).mpr
    intro s hs
    obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hs
    exact compareExponents (lt_of_le_of_ne (t.min'_le s hin) (Ne.symm hne)) _ _
  filter_upwards [terms,smaller] with n hn hs
  obtain ⟨hne,hval⟩ := hn r hr
  have lead := leadingTerm v ultra (f n) (t.erase r) (f n r) hne (by
    intro s h
    obtain ⟨hne',hv'⟩ := hn s (Finset.mem_of_mem_erase h)
    exact ⟨hne',by rw [hval,hv']; exact hs s h⟩)
  rw [Finset.add_sum_erase t (f n) hr] at lead
  exact ⟨lead.1,lead.2.trans hval⟩

end Q473Plus.Exact
