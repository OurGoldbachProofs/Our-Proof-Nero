import Q484.Compression.BoxCount
import Q484.Scales.CoordinateSize

namespace Q484.Stopping
open Q484.Compression Q484.Scales

theorem target_box_card {σ : Type} [Fintype σ] [DecidableEq σ] (full : Finset σ)
    {m J : ℕ} (hm : 1 ≤ m) (hJ : J ≤ m^2) :
    Fintype.card (RetainedBox full m J) ≤ m^(2*Fintype.card σ) := by
  rw [Fintype.card_congr (retainedBoxEquiv full m J), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hfull : m ≤ m^2 := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ 2 by decide)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hfull full.card)
    ((coordinate_jet_bound _ _).trans (Nat.pow_le_pow_left hJ _))).trans ?_
  rw [← pow_add, Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ full), ← pow_mul]

end Q484.Stopping
