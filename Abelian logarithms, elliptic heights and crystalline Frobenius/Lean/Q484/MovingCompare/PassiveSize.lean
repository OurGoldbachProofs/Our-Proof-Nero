import Q484.MovingCompare.PassiveGrowth
namespace Q484.MovingCompare
open Q484.Scales Filter Real

theorem passiveSize_pos {m : ℕ} (d k : ℕ) (hm : 0 < m) : 0 < passiveSize m d k := by
  unfold passiveSize
  dsimp only
  apply Nat.mul_pos
  · apply Nat.mul_pos
    · apply pow_pos
      exact Nat.mul_pos (by positivity) (Nat.choose_pos (Nat.le_add_left _ _))
    · positivity
  · exact Nat.choose_pos (Nat.le_add_left _ _)

theorem passive_size_bound {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ}
    (hk : 2 ≤ k) (d : ℕ) :
    ∀ᶠ i in atTop,
      let L := ⌈(X (m i))^3⌉₊
      let H := passiveSize (m i) d k
      0 < H ∧ log H ≤ (2*(k:ℝ)*d + 2*((1+d)^k:ℕ))*((k:ℝ)+4)*(L:ℝ)^(k-1)*X (m i) := by
  filter_upwards [proper_scale scale k d, full_scale scale 1,
    scale.m_top.eventually (eventually_gt_atTop 0)] with i hp hl hm
  intro L H
  have hL : 0 < L^1 := hl.1
  rw [pow_one] at hL
  exact ⟨passiveSize_pos d k hm, passive_card hk hL hp.1 hp.2.1 hp.2.2.1 hp.2.2.2⟩

end Q484.MovingCompare
