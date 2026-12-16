import Q484.Spectral.ImageTarget

namespace Q484.Spectral
open Q484.Tensor Real

theorem targetPullback (T : ImageTarget) (h : T.ordinary) (a : ℝ) (ha : 0 < a)
    (p : ℝ × ℝ → T.Y)
    (hp : ∀ u v, a * T.dist (p u) (p v) ≤ cartesianLength u v) :
    ∃ f : ProbeImage, T.realizes f a p := by
  have move : ProbeMovementLaw (fun S _ x D _ V => a * T.cost S (p ∘ x) D V) := by
    intro S _ x y D _ V hv
    have ht := mul_le_mul_of_nonneg_left (h.transport S (p ∘ x) (p ∘ y) D V hv) ha.le
    rw [mul_add, Finset.mul_sum] at ht
    refine ht.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right (hp (x i) (y i))
    obtain ⟨z, _⟩ := Function.ne_iff.mp hv
    letI : Nonempty (D i) := ⟨z i⟩
    have hc : (1 : ℝ) ≤ Fintype.card (D i) := by
      exact_mod_cast (show 1 ≤ Fintype.card (D i) from Fintype.card_pos)
    exact div_nonneg (log_nonneg hc) (log_nonneg (by norm_num))
  exact ⟨{
    cost := fun S _ x D _ V => a * T.cost S (p ∘ x) D V
    metric := fun u v => a * T.dist (p u) (p v)
    nonneg := fun u v => mul_nonneg ha.le (h.nonneg (p u) (p v))
    self := fun u => by rw [h.self, mul_zero]
    short := hp
    move := move
  }, ha, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end Q484.Spectral
