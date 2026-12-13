import MultDefs
open MeasureTheory Set
open scoped ENNReal
namespace Multiples
theorem scaled_lower (w : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (A : Set ℝ) (hA : MeasurableSet A)
    (h : ∀ x, a * x ∈ A → b ≤ w x) :
    ENNReal.ofReal (b / a) * volume A ≤
      ∫⁻ x in ((fun x => a * x) ⁻¹' A), ENNReal.ofReal (w x) := by
  have hh : (∫⁻ _ in ((fun x => a * x) ⁻¹' A), ENNReal.ofReal b) ≤
      ∫⁻ x in ((fun x => a * x) ⁻¹' A), ENNReal.ofReal (w x) := by
    apply setLIntegral_mono' (hA.preimage (by fun_prop))
    intro x hx
    exact ENNReal.ofReal_le_ofReal (h x hx)
  rw [setLIntegral_const, Real.volume_preimage_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha),
    ← mul_assoc, ← ENNReal.ofReal_mul hb, ← div_eq_mul_inv] at hh
  exact hh
set_option maxHeartbeats 1600000
private theorem index_le {x : ℝ} {m : ℕ} (hx : 4/3 < x) (hu : (m : ℝ)*x ∈ equalitySet) : m ≤ 5 := by
  by_contra! h
  have hm : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
  have high : 7 < (m:ℝ)*x := by nlinarith
  simp only [equalitySet, mem_union, mem_Ioc] at hu
  rcases hu with (((⟨_,u⟩|⟨_,u⟩)|⟨_,u⟩)|⟨_,u⟩)|⟨_,u⟩ <;> linarith

theorem holes_lower {S : Set ℝ} (hs : MeasurableSet S) :
    ∃ H : Set ℝ, MeasurableSet H ∧
      (∀ x ∈ H, ∀ m : ℕ, 0 < m → (m:ℝ)*x ∉ S ∩ equalitySet) ∧
      (ENNReal.ofReal (5/12) * volume (Ioc (20/3) (27/4) \ S) +
       ENNReal.ofReal (19/40) * volume (Ioc (9/2) (14/3) \ S) ≤
         ∫⁻ x in H, ENNReal.ofReal (weight (27/4) x)) := by
  let A := (fun x : ℝ => 5*x) ⁻¹' (Ioc (20/3) (27/4) \ S)
  let B := (fun x : ℝ => 3*x) ⁻¹' (Ioc (9/2) (14/3) \ S)
  have ma : MeasurableSet A := (measurableSet_Ioc.diff hs).preimage (by fun_prop)
  have mb : MeasurableSet B := (measurableSet_Ioc.diff hs).preimage (by fun_prop)
  have dj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hx' : 5*x ≤ 27/4 := hx.1.2
    have hy' : 9/2 < 3*x := hy.1.1
    linarith
  refine ⟨A ∪ B, ma.union mb, ?_, ?_⟩
  · intro x hx m hm h
    rcases hx with hx|hx
    · have lo : 20/3 < 5*x := hx.1.1
      have hi : 5*x ≤ 27/4 := hx.1.2
      have miss : 5*x ∉ S := hx.2
      have le := index_le (by linarith : 4/3 < x) h.2
      rcases h with ⟨hsx,hu⟩
      simp only [equalitySet, mem_union, mem_Ioc] at hu
      interval_cases m <;> norm_num at hsx hu <;> first | exact miss hsx | (rcases hu with (((h|h)|h)|h)|h <;> linarith)
    · have lo : 9/2 < 3*x := hx.1.1
      have hi : 3*x ≤ 14/3 := hx.1.2
      have miss : 3*x ∉ S := hx.2
      have le := index_le (by linarith : 4/3 < x) h.2
      rcases h with ⟨hsx,hu⟩
      simp only [equalitySet, mem_union, mem_Ioc] at hu
      interval_cases m <;> norm_num at hsx hu <;> first | exact miss hsx | (rcases hu with (((h|h)|h)|h)|h <;> linarith)
  · rw [Measure.restrict_union dj mb, lintegral_add_measure]
    apply add_le_add
    · rw [show (5/12:ℝ) = 25/12/5 by norm_num]
      apply scaled_lower _ 5 _ (by norm_num) (by norm_num) _ (measurableSet_Ioc.diff hs)
      intro x hx
      rcases hx with ⟨⟨lo,hi⟩,_⟩
      simp only [weight, cutoff, min_self]
      rw [if_pos (by constructor <;> linarith),
          if_pos (by constructor <;> linarith),
          if_pos (by constructor <;> linarith),
          if_neg (by intro h; linarith),
          if_pos (by constructor <;> linarith)]
      norm_num
    · rw [show (19/40:ℝ) = 57/40/3 by norm_num]
      apply scaled_lower _ 3 _ (by norm_num) (by norm_num) _ (measurableSet_Ioc.diff hs)
      intro x hx
      rcases hx with ⟨⟨lo,hi⟩,_⟩
      simp only [weight, cutoff, min_self]
      rw [if_pos (by constructor <;> linarith),
          if_pos (by constructor <;> linarith),
          if_neg (by intro h; linarith),
          if_neg (by intro h; linarith),
          if_neg (by intro h; linarith)]
      norm_num
#print axioms holes_lower
end Multiples
