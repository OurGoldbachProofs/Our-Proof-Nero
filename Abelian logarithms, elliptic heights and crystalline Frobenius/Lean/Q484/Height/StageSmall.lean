import Q484.Stopping.Distance

namespace Q484.Height
open Filter Q484.Stopping

theorem stage_small (d : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ (R : ℕ) (δ : ℝ), R ≤ 2^(l^4) → 0 ≤ δ →
      δ ≤ ((2:ℝ)^(2*l^5))⁻¹ →
      (d:ℝ)*((d.factorial:ℝ)*((R:ℝ)+1)^d*δ) ≤ ((2:ℝ)^(l^5))⁻¹ := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((d:ℝ)*(d.factorial:ℝ)) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (k+2*d+1)] with l hl
  intro R δ hR hδ he
  have hl4 : 1 ≤ l^4 := by exact Nat.succ_le_of_lt (pow_pos (by omega : 0 < l) 4)
  have hex : k + (l^4+1)*d ≤ l^5 := by
    calc
      _ ≤ (k+2*d)*l^4 := by
        nlinarith [Nat.mul_le_mul_left k hl4, Nat.mul_le_mul_left d hl4]
      _ ≤ l*l^4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hr : (R:ℝ)+1 ≤ (2:ℝ)^(l^4+1) := by
    have h : (R:ℝ) ≤ (2:ℝ)^(l^4) := by exact_mod_cast hR
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := l^4)]
  have hb : (d:ℝ)*d.factorial*((R:ℝ)+1)^d ≤ (2:ℝ)^(l^5) := by
    refine (mul_le_mul hk.le (pow_le_pow_left₀ (by positivity) hr d)
      (by positivity) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hex
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_mul hb he hδ (by positivity)).trans ?_
  rw [Nat.mul_comm 2 (l^5), pow_mul (2:ℝ) (l^5) 2, pow_two]
  exact le_of_eq (by field_simp)

theorem stage_distance_small {κ : Type*} [Fintype κ] :
    ∀ᶠ l : ℕ in atTop, ∀ (S : Set (κ → ℤ)) (h : κ → ℂ) (H : ℕ → ℤ)
      (ε : ℕ → ℝ) (j R : ℕ) (δ : ℝ), (∀ g ∈ S, integralForm ℂ g h = 0) →
      (∀ g ∈ stageForms S h H ε j, ∀ a, (g a).natAbs ≤ R) →
      R ≤ 2^(l^4) → 0 ≤ δ → δ ≤ ((2:ℝ)^(2*l^5))⁻¹ → (∀ t < j, ε t ≤ δ) →
      ∃ v ∈ equationSpace ℂ (stageForms S h H ε j), ‖h - v‖ ≤ ((2:ℝ)^(l^5))⁻¹ := by
  filter_upwards [stage_small (Fintype.card κ)] with l hl
  intro S h H ε j R δ hs hb hR hδ hd he
  obtain ⟨v,hv,herr⟩ := stage_distance S h H ε j R δ hs hb hδ he
  exact ⟨v,hv,herr.trans (hl R δ hR hδ hd)⟩

end Q484.Height


