import Q484.Scales.CoordinateSize
import Q484.Scales.Absorption

namespace Q484.PositiveSection
open Q484.Scales Filter

theorem movingPaperBox {m D : ℕ → ℕ} (scale : PaperScale m D) (a p : ℝ)
    (ha : 0 ≤ a) (hp : 1 ≤ p) (k : ℕ) :
    ∀ᶠ i in atTop, let S := precision a (m i) (D i)
    let R := smoothR (m i)^p
    ∀ X g : ℕ, g ≤ X → X ≤ 2^(auxU k (m i)/2) →
      (g : ℝ) ≤ Real.exp (S*R) ∧ (X : ℝ) ≤ Real.exp (S*R) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (scale.U_R k 1 (show (0:ℝ) < 1 by norm_num)).def
      (show (0:ℝ) < 1 by norm_num)] with i hm hD hr hu
  intro S R X g hg hX
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le
    (show (1 : ℝ) ≤ m i by exact_mod_cast hm)
    (Real.one_le_rpow (show (1 : ℝ) ≤ D i by exact_mod_cast hD) (by positivity))
  have hU : (auxU k (m i) : ℝ) ≤ smoothR (m i) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (smoothR_pos _), one_mul] using hu
  have hR : smoothR (m i) ≤ R := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ smoothR (m i) from hr) hp
  have ht : ((auxU k (m i) / 2 : ℕ) : ℝ) ≤ S*R :=
    (Nat.cast_le.mpr (Nat.div_le_self _ 2)).trans (hU.trans
      (hR.trans (le_mul_of_one_le_left ((smoothR_pos _).le.trans hR) hS)))
  have hx : (X : ℝ) ≤ Real.exp (S*R) := by
    refine (Nat.cast_le.mpr hX).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine le_trans (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _) ?_
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.mpr ht
  exact ⟨(Nat.cast_le.mpr hg).trans hx, hx⟩

theorem movingPaperCardMid (A B C : Type*) [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty C] :
    Fintype.card B ≤ Fintype.card (A × B × C) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨c⟩ := ‹Nonempty C›
  exact Fintype.card_le_of_injective
    (fun b : B => (a, b, c))
    (fun _ _ h => congrArg (fun t : A × B × C => t.2.1) h)

#print axioms movingPaperBox
#print axioms movingPaperCardMid
end Q484.PositiveSection
