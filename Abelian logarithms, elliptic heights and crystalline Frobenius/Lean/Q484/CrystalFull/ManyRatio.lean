import Q484.CrystalFull.ManyQuotient
import Q484.General.Upper

namespace Q484.CrystalFull
open Finset
open scoped Classical

theorem image_event_ratio {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (event : H → Prop) :
    ((univ.filter event).card : ℝ) / (univ : Finset H).card =
    ((univ.filter fun g => event (f g)).card : ℝ) / (univ : Finset G).card := by
  let w : H → ℕ := fun t => if event t then 1 else 0
  have row (g : G) : ∑ t : H, w (f g * t) = ∑ t : H, w t :=
    Equiv.sum_comp (Equiv.mulLeft (f g)) w
  have col (t : H) : ∑ g : G, w (f g * t) = ∑ g : G, w (f g) := by
    obtain ⟨k,rfl⟩ := hf t
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight k) (fun g => w (f g))
  have eq : Fintype.card G * (univ.filter event).card =
      Fintype.card H * (univ.filter fun g => event (f g)).card := by
    calc
      _ = ∑ g : G, ∑ t : H, w (f g * t) := by
        simp_rw [row]
        simp [w, sum_boole]
      _ = ∑ t : H, ∑ g : G, w (f g * t) := sum_comm
      _ = _ := by
        simp_rw [col]
        simp [w, sum_boole]
  rw [div_eq_div_iff (by simp [Fintype.card_ne_zero]) (by simp [Fintype.card_ne_zero]), card_univ, card_univ, mul_comm,
    mul_comm _ (Fintype.card H : ℝ)]
  exact_mod_cast eq

end Q484.CrystalFull


