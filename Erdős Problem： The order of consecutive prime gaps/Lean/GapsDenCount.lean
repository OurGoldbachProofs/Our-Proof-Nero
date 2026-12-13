import Mathlib
open Filter Finset
open scoped Classical
namespace Gaps.Density

theorem count_threshold (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) ∧ 2 * Real.log (N : ℝ) ≤ δ * N / 2 := by
  have t : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    t.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < δ / 4 by positivity))]
    with n hl hb
  change 1 ≤ Real.log (n : ℝ) at hl
  change ‖Real.log (n : ℝ)‖ ≤ δ / 4 * ‖(n : ℝ)‖ at hb
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (n : ℝ)), Real.norm_of_nonneg (Nat.cast_nonneg n)] at hb
  exact ⟨hl,by linarith⟩

theorem count_starts (P : ℕ → Prop) (N : ℕ) (δ : ℝ) (hl : 1 ≤ Real.log N)
    (hs : 2 * Real.log N ≤ δ * N / 2)
    (h : δ * N ≤ (((Ioc N (2*N)).filter fun n => ∃ p : ℕ, n ≤ p ∧ (p : ℝ) ≤ n + Real.log N ∧ P p).card : ℝ)) :
    δ / 4 * N / Real.log N ≤ (((Ioc N (2*N)).filter P).card : ℝ) := by
  let starts := (Ioc N (2*N)).filter P
  let offsets := range (⌊Real.log N⌋₊ + 1)
  have sub : ((Ioc N (2*N)).filter fun n => ∃ p : ℕ, n ≤ p ∧ (p : ℝ) ≤ n + Real.log N ∧ P p) ⊆
      (starts ×ˢ offsets).image (fun v => v.1 - v.2) ∪ offsets.image (fun d => 2*N-d) := by
    intro n hn
    obtain ⟨hn,p,le,bound,hp⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
    have off : p - n ≤ ⌊Real.log N⌋₊ := Nat.le_floor (by rw [Nat.cast_sub le]; linarith)
    apply mem_union.mpr
    by_cases hpn : p ≤ 2*N
    · left
      apply mem_image.mpr
      refine ⟨(p,p-n),mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo.trans_le le,hpn⟩,hp⟩,
        mem_range.mpr (Nat.lt_succ_of_le off)⟩,?_⟩
      change p - (p-n) = n
      omega
    · right
      exact mem_image.mpr ⟨2*N-n,mem_range.mpr (by omega),by omega⟩
  have c := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_product] at c
  have b : δ * N ≤ (starts.card : ℝ) * offsets.card + offsets.card :=
    h.trans (by exact_mod_cast c)
  have l : (offsets.card : ℝ) ≤ 2 * Real.log N := by
    unfold offsets
    rw [card_range,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ Real.log N by linarith)]
  apply (div_le_iff₀ (show 0 < Real.log N by linarith)).mpr
  change _ ≤ (starts.card : ℝ) * Real.log N
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) starts.card)]

#print axioms count_starts
#print axioms count_threshold
end Gaps.Density
