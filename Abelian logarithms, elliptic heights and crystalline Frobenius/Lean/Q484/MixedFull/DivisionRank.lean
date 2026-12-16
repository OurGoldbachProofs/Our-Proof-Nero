import Q484.Smooth.JetLayers
import Q484.MixedFull.SignedSample
namespace Q484.Mixed
open Q484.Smooth
open scoped Classical
variable {d N R b : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem division_box_rank (J : ℕ) (bad : Finset G) (hr : 0 < R)
    (hb : bad.card * R^31 ≤ b * Fintype.card G) :
    (2*d*Fintype.card (JetIndex d J × (Fin d → Fin N))/R^40 +
      bad.card * (jetIndices d J).card)*R^31 ≤
       (2*d+b) * Fintype.card (JetIndex d J × G) := by
  have e : Fintype.card G = Fintype.card (Fin d → Fin N) :=
    Fintype.card_congr (frequencyEquiv (fun x : G => x.toAdd) ⟨fun _ _ h => congrArg Multiplicative.ofAdd h, fun y => ⟨Multiplicative.ofAdd y,rfl⟩⟩)
  rw [Nat.add_mul, Nat.add_mul, Fintype.card_prod, Fintype.card_prod, ← e]
  apply Nat.add_le_add
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide : 31 ≤ 40))).trans
      (Nat.div_mul_le_self _ _)
  · rw [jetIndices_card_eq]
    calc
      _ = (bad.card * R^31) * Fintype.card (JetIndex d J) := by ring
      _ ≤ (b * Fintype.card G) * Fintype.card (JetIndex d J) := Nat.mul_le_mul_right _ hb
      _ = _ := by ring
end Q484.Mixed
