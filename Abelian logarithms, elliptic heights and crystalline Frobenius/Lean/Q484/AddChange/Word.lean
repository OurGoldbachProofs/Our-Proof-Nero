import Mathlib

namespace Q484.AddChange

variable {W X Y L : Type*} [Field L] [Fintype Y] [DecidableEq Y]
  (U : W → Matrix Y Y L) (F : L → Prop) (ix : Y → X) (p : W → Equiv.Perm X)
  (T : Finset X) (v : AbsoluteValue L ℝ) (B : ℝ)
  (hs : ∀ w y z, U w y z ≠ 0 → ix y = p w (ix z))
  (hF : ∀ w y z, ix z ∈ T → F (U w y z))
  (hv : ∀ a, F a → v a ≤ Real.exp B) (hB : 0 ≤ B)

include hs in
theorem word_support (l : List W) (y z : Y) (h : (l.map U).prod y z ≠ 0) :
    ix y = (l.map p).prod (ix z) := by
  induction l generalizing y with
  | nil =>
    by_cases e : y = z
    · simp [e]
    · simp [Matrix.one_apply, e] at h
  | cons w l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply] at h
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hj
    rw [hs w y j ha, ih j hb, List.map_cons, List.prod_cons]
    rfl

include hs hF hv hB

private theorem word_bound_aux (c : ℝ) (hc : 0 ≤ c)
    (sumBound : ∀ (f : Y → L) (R : ℝ), 0 ≤ R → (∀ j, v (f j) ≤ R) →
      v (∑ j, f j) ≤ Real.exp c * R)
    (l : List W) (N : ℕ) (hN : l.length ≤ N) (z : Y)
    (hz : ∀ s : List W, s <:+ l → (s.map p).prod (ix z) ∈ T) (y : Y) :
    v ((l.map U).prod y z) ≤ Real.exp ((N : ℝ) * (B + c)) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (add_nonneg hB hc)))
  clear hN
  induction l generalizing y with
  | nil =>
    by_cases e : y = z <;> simp [Matrix.one_apply, e]
  | cons w l ih =>
    have ht : (l.map p).prod (ix z) ∈ T := hz l ⟨[w], rfl⟩
    have hz' : ∀ s : List W, s <:+ l → (s.map p).prod (ix z) ∈ T := by
      rintro s ⟨t, rfl⟩
      exact hz s ⟨w :: t, rfl⟩
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine (sumBound _ (Real.exp B * Real.exp ((l.length : ℝ) * (B + c)))
      (by positivity) ?_).trans ?_
    · intro j
      by_cases hj : (l.map U).prod j z = 0
      · rw [hj, mul_zero, map_zero]
        positivity
      have hmem : ix j ∈ T := by rw [word_support U ix p hs l j z hj]; exact ht
      rw [map_mul]
      exact mul_le_mul (hv _ (hF w y j hmem)) (ih hz' j) (v.nonneg _) (Real.exp_pos _).le
    · rw [← Real.exp_add, ← Real.exp_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (congrArg Real.exp (by ring))

theorem word_bound (l : List W) (N : ℕ) (hN : l.length ≤ N) (z : Y)
    (hz : ∀ s : List W, s <:+ l → (s.map p).prod (ix z) ∈ T) (y : Y) :
    v ((l.map U).prod y z) ≤ Real.exp ((N : ℝ) * (B + Real.log (Fintype.card Y + 1))) := by
  refine word_bound_aux U F ix p T v B hs hF hv hB _
    (Real.log_nonneg (by simp)) ?_ l N hN z hz y
  intro f R hR hf
  rw [Real.exp_log (by positivity)]
  suffices ∀ s : Finset Y, v (∑ j ∈ s, f j) ≤ (s.card : ℝ) * R by
    exact (this Finset.univ).trans (mul_le_mul_of_nonneg_right (by simp) hR)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm _ R]
    exact (v.add_le _ _).trans (add_le_add (hf j) ih)

theorem word_bound_ultra (hna : IsNonarchimedean v)
    (l : List W) (N : ℕ) (hN : l.length ≤ N) (z : Y)
    (hz : ∀ s : List W, s <:+ l → (s.map p).prod (ix z) ∈ T) (y : Y) :
    v ((l.map U).prod y z) ≤ Real.exp ((N : ℝ) * B) := by
  have hsum (f : Y → L) (R : ℝ) (hR : 0 ≤ R) (hf : ∀ j, v (f j) ≤ R) :
      v (∑ j, f j) ≤ Real.exp 0 * R := by
    rw [Real.exp_zero, one_mul]
    suffices ∀ s : Finset Y, v (∑ j ∈ s, f j) ≤ R from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hR
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (hna _ _).trans (max_le (hf j) ih)
  simpa only [add_zero] using
    word_bound_aux U F ix p T v B hs hF hv hB 0 le_rfl hsum l N hN z hz y

end Q484.AddChange
