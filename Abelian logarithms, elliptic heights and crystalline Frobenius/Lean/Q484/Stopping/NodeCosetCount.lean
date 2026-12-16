import Q484.Scales.CoordinateSize
import Q484.Scales.Paper

namespace Q484.Stopping
open Q484.Scales Filter

theorem nodeCosetCard {κ : Type} [Fintype κ] {N : ℕ} [NeZero N]
    (S : AddSubgroup (κ → ZMod N)) (T : AddSubgroup S) :
    Nat.card (S ⧸ T) ≤ N ^ Fintype.card κ := by
  classical
  calc
    Nat.card (S ⧸ T) ≤ Nat.card S :=
      Nat.card_le_card_of_surjective (QuotientAddGroup.mk : S → S ⧸ T)
        QuotientAddGroup.mk_surjective
    _ ≤ Nat.card (κ → ZMod N) :=
      Nat.card_le_card_of_injective (fun x : S => x.val) Subtype.val_injective
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

/-- The bound is uniform over all subgroups and quotient choices in nodeCoset. -/
theorem nodeCosetCount {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) (c : ℕ) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ j in atTop, ∀ {κ : Type} [Fintype κ] [NeZero (seq j ^ k)],
      k * Fintype.card κ ≤ c →
      ∀ (S : AddSubgroup (κ → ZMod (seq j ^ k))) (T : AddSubgroup S),
        (Nat.card (S ⧸ T) : ℝ) ≤ (2 : ℝ) ^ (smoothR (seq j) ^ z) := by
  filter_upwards [scale.m_top.eventually (grid_size hk c),
    scale.m_top.eventually (eventually_ge_atTop 1),
    (scale.U_R k 1 hz).def zero_lt_one] with j hgrid hm hu
  intro κ _ _ hκ S T
  have hr : 0 < smoothR (seq j) := smoothR_pos _
  have hle : (auxU k (seq j) : ℝ) ≤ smoothR (seq j) ^ z := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ smoothR (seq j) ^ z), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (seq j))),
      one_mul] using hu
  have hcard := nodeCosetCard S T
  rw [← pow_mul] at hcard
  have hbound := hcard.trans ((Nat.pow_le_pow_right hm hκ).trans hgrid)
  calc
    _ ≤ (2 : ℝ) ^ auxU k (seq j) := by exact_mod_cast hbound
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle

end Q484.Stopping
