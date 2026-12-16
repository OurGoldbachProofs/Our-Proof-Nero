import Q484.FourierCut.SiteGeometry
import Q484.Tubes.Rows

namespace Q484.FourierCut
open Q484.Tubes

theorem rows_siteTube_count {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (h : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N : ℕ) (R eps : ℝ), 0 < N → 1 ≤ R →
      eps ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ eps →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (grid : H ≃ (Fin d → Fin N)),
      (polarRows grid f 0 a eps).card ≤ ⌊C * (R ^ (41 : ℝ))⁻¹ * (N : ℝ)^d⌋₊) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      (siteTube N η {x | f x < η}).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N) := by
  classical
  obtain ⟨c,C,hc,hC,hh⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  intro N W η hn hw hcw he hm
  have hp : 0 < (W : ℝ) := zero_lt_one.trans_le hw
  have hη : 0 ≤ η := by linarith [show 0 ≤ 1 / (N : ℝ) by positivity]
  let s := siteTube N η {x | f x < η}
  have hs : s ⊆ polarRows (Equiv.refl (Fin d → Fin N)) f 0 0 (8 * η) := by
    intro x hx
    unfold s siteTube at hx
    obtain ⟨y,hy,hd⟩ := (Finset.mem_filter.mp hx).2
    change f y < η at hy
    unfold polarRows
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, 0, ?_, ?_, ?_⟩
    · simp only [sub_self, abs_zero]; linarith
    · change dist (gridPoint x) y ≤ 8 * η
      linarith
    · rw [zero_smul, add_zero]; linarith
  have hb := (Finset.card_le_card hs).trans
    (hh N W (8 * η) hn hw he hm 0 (by norm_num) _ (Equiv.refl _))
  rw [show (41 : ℝ) = ((41 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hb
  have h' := (Nat.le_floor_iff (by positivity : 0 ≤ C * ((W : ℝ)^41)⁻¹ * (N : ℝ)^d)).mp hb
  have h'' : (s.card : ℝ) * (W : ℝ)^40 ≤ (N : ℝ)^d := by
    calc
      _ ≤ C * ((W : ℝ)^41)⁻¹ * (N : ℝ)^d * (W : ℝ)^40 :=
        mul_le_mul_of_nonneg_right h' (by positivity)
      _ = (C / W) * (N : ℝ)^d := by field_simp
      _ ≤ 1 * (N : ℝ)^d :=
        mul_le_mul_of_nonneg_right ((div_le_one hp).mpr hcw) (by positivity)
      _ = _ := one_mul _
  change s.card * W ^ 40 ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast h''

theorem finite_siteTube_count {d p : ℕ} (f : Fin p → (Fin d → ℝ) → ℝ)
    (h : ∀ j, ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      (siteTube N η {x | f j x < η}).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      ∀ j, (siteTube N η {x | f j x < η}).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N) := by
  choose c C hc hC hh using h
  obtain ⟨u,hu⟩ := (Set.finite_range c).bddAbove
  obtain ⟨v,hv⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 u, max 0 v, zero_lt_one.trans_le (le_max_left _ _), le_max_left _ _, ?_⟩
  intro N W η hn hw hcW he hm j
  have hj : C j ≤ v := hv (Set.mem_range_self j)
  have hj' : c j ≤ u := hu (Set.mem_range_self j)
  refine hh j N W η hn hw (hj.trans ((le_max_right _ _).trans hcW)) (he.trans ?_) hm
  have hp : 0 < (W : ℝ) := zero_lt_one.trans_le hw
  rw [← one_div, ← one_div ((W : ℝ) ^ c j)]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp (c j))
    (Real.rpow_le_rpow_of_exponent_le hw (hj'.trans (le_max_right _ _)))

end Q484.FourierCut
