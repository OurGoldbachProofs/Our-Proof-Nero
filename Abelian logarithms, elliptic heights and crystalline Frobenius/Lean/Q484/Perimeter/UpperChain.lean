import Mathlib

namespace Q484.Perimeter

theorem leftmost_exists {S : Set (ℝ × ℝ)} (hS : S.Finite) (hn : S.Nonempty)
    (U R : (ℝ × ℝ) → ℝ) :
    ∃ a ∈ S, (∀ y ∈ S, U a ≤ U y) ∧ ∀ y ∈ S, U y = U a → R y ≤ R a := by
  classical
  obtain ⟨b, hb⟩ := hn
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image hS.toFinset U
    ⟨b, hS.mem_toFinset.mpr hb⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
    (hS.toFinset.filter (fun y => U y = U c)) R
    ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  obtain ⟨haS, hac⟩ := Finset.mem_filter.mp ha
  refine ⟨a, hS.mem_toFinset.mp haS, ?_, ?_⟩
  · intro y hy
    rw [hac]
    exact hmin y (hS.mem_toFinset.mpr hy)
  · intro y hy hya
    exact hmax y (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hy, hya.trans hac⟩)

/- Choose the rightmost contact of the steepest secant to the right.
Every point farther right is strictly below that secant. -/
private theorem rightmostSecant {S : Set (ℝ × ℝ)} (hS : S.Finite)
    (U R : (ℝ × ℝ) → ℝ) {a : ℝ × ℝ} (hr : ∃ y ∈ S, U a < U y) :
    ∃ p ∈ S, U a < U p ∧ ∃ m : ℝ,
      R p = R a + m * (U p - U a) ∧
      (∀ y ∈ S, U a < U y → R y ≤ R a + m * (U y - U a)) ∧
      (∀ y ∈ S, U p < U y → R y < R a + m * (U y - U a)) := by
  classical
  let T := hS.toFinset.filter (fun y => U a < U y)
  have hT (y) : y ∈ T ↔ y ∈ S ∧ U a < U y := by simp [T]
  let slope (y : ℝ × ℝ) := (R y - R a) / (U y - U a)
  obtain ⟨b, hb, hab⟩ := hr
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image T slope ⟨b, (hT b).mpr ⟨hb, hab⟩⟩
  obtain ⟨p, hp, hright⟩ := Finset.exists_max_image
    (T.filter (fun y => slope y = slope c)) U
    ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  obtain ⟨hpT, hpc⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpS, hap⟩ := (hT p).mp hpT
  refine ⟨p, hpS, hap, slope c, ?_, ?_, ?_⟩
  · change (R p - R a) / (U p - U a) = slope c at hpc
    have he := (div_eq_iff (sub_pos.mpr hap).ne').mp hpc
    linarith only [he]
  · intro y hy hay
    have hs : (R y - R a) / (U y - U a) ≤ slope c := hmax y ((hT y).mpr ⟨hy, hay⟩)
    have he := (div_le_iff₀ (sub_pos.mpr hay)).mp hs
    linarith only [he]
  · intro y hy hpy
    have hay := hap.trans hpy
    have hyT := (hT y).mpr ⟨hy, hay⟩
    have hlt : slope y < slope c := lt_of_le_of_ne (hmax y hyT)
      (fun he => hpy.not_ge (hright y (Finset.mem_filter.mpr ⟨hyT, he⟩)))
    change (R y - R a) / (U y - U a) < slope c at hlt
    have he := (div_lt_iff₀ (sub_pos.mpr hay)).mp hlt
    linarith only [he]

theorem upperChain_exists {S : Set (ℝ × ℝ)} (hS : S.Finite)
    (U R : (ℝ × ℝ) → ℝ) {a : ℝ × ℝ} (ha : a ∈ S)
    (hmin : ∀ y ∈ S, U a ≤ U y)
    (htie : ∀ y ∈ S, U y = U a → R y ≤ R a)
    (hr : ∃ y ∈ S, U a < U y) :
    ∃ p ∈ S, U a < U p ∧ ∃ m : ℝ, R p = R a + m * (U p - U a) ∧
      (∀ y ∈ S, R y ≤ R a + m * (U y - U a)) ∧
      ((∀ y ∈ S, U y ≤ U p) ∨ ∃ q ∈ S, U p < U q ∧ ∃ n : ℝ, n < m ∧
        R q = R p + n * (U q - U p) ∧ ∀ y ∈ S, R y ≤ R p + n * (U y - U p)) := by
  clear ha
  obtain ⟨p, hp, hap, m, he, hupper, hstrict⟩ := rightmostSecant hS U R hr
  have hline : ∀ y ∈ S, R y ≤ R a + m * (U y - U a) := by
    intro y hy
    rcases (hmin y hy).eq_or_lt with h | h
    · simpa only [h.symm, sub_self, mul_zero, add_zero] using htie y hy h.symm
    · exact hupper y hy h
  refine ⟨p, hp, hap, m, he, hline, ?_⟩
  by_cases h : ∀ y ∈ S, U y ≤ U p
  · exact Or.inl h
  push Not at h
  obtain ⟨q, hq, hpq, n, hf, hnext, _⟩ := rightmostSecant hS U R h
  have hnm : n < m := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hpq).le
    linarith only [hf, he, hstrict q hq hpq]
  refine Or.inr ⟨q, hq, hpq, n, hnm, hf, ?_⟩
  intro y hy
  rcases le_or_gt (U y) (U p) with hleft | hright
  · have hprod := mul_le_mul_of_nonneg_right hnm.le (sub_nonneg.mpr hleft)
    linarith only [hprod, he, hline y hy]
  · exact hnext y hy hright

end Q484.Perimeter
