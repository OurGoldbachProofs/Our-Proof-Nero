import Q484.Local.ProductTests
import Q484.Main.GridDiscard
import Q484.Division.ReceivingGrid

namespace Q484.Local
open Finset Q484.Main Q484.Division Q484.Readout
open scoped Classical Fin.CommRing

theorem translationFiber {n N : ℕ} [NeZero N]
    (bad : Fin N → Finset (Fin n → ZMod N)) (c q : ℕ)
    (h : ∀ j, (bad j).card * N^2 ≤ c * Nat.card (Fin n → ZMod N))
    (hq : (n+1)*c*q ≤ N^2) (x : FullGrid (Fin n) N) :
    (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ ∀ j, gridLabel (x + gridTorsionEmbed (Fin n) N a) j ∉
        bad (x + gridTorsionEmbed (Fin n) N a).1).card * q ≤
      Fintype.card (Option (Fin n) → Fin n → ZMod N) := by
  let s := fun j => (bad x.1).map (Equiv.addLeft (gridLabel x j)).symm.toEmbedding
  let failures := fun j => univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
    a j ∈ s j
  have cover : (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ ∀ j, gridLabel (x + gridTorsionEmbed (Fin n) N a) j ∉
        bad (x + gridTorsionEmbed (Fin n) N a).1) ⊆ univ.biUnion failures := by
    intro a ha
    obtain ⟨j, hj⟩ := not_forall.mp (mem_filter.mp ha).2
    have ht : gridLabel (x + gridTorsionEmbed (Fin n) N a) j =
        gridLabel x j + a j := by cases j <;> rfl
    have he : (x + gridTorsionEmbed (Fin n) N a).1 = x.1 := by
      change x.1 + 0 = x.1
      exact add_zero _
    rw [ht, he] at hj
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _,
      mem_map.mpr ⟨_, not_not.mp hj, (Equiv.addLeft (gridLabel x j)).symm_apply_apply (a j)⟩⟩⟩
  have bound (j : Option (Fin n)) : (failures j).card ≤
      (bad x.1).card * Fintype.card (Fin n → ZMod N)^n := by
    simpa only [s, failures, card_map, Fintype.card_option, Fintype.card_fin,
      Nat.add_sub_cancel] using product_fiber_count j (s j)
  have total := (card_le_card cover).trans
    (card_biUnion_le.trans (sum_le_sum (fun j _ => bound j)))
  rw [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, smul_eq_mul] at total
  have scale : (n+1) * (bad x.1).card * q ≤ Fintype.card (Fin n → ZMod N) := by
    have hn : 0 < N^2 := pow_pos (NeZero.pos N) _
    refine Nat.le_of_mul_le_mul_right ?_ hn
    calc
      _ = ((n+1)*q) * ((bad x.1).card * N^2) := by ring
      _ ≤ ((n+1)*q) * (c * Nat.card (Fin n → ZMod N)) := Nat.mul_le_mul_left _ (h x.1)
      _ = Fintype.card (Fin n → ZMod N) * ((n+1)*c*q) := by
        rw [Nat.card_eq_fintype_card]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  refine (Nat.mul_le_mul_right q total).trans ?_
  have hcard : Fintype.card (Option (Fin n) → Fin n → ZMod N) =
      Fintype.card (Fin n → ZMod N) ^ Fintype.card (Option (Fin n)) := Fintype.card_fun
  rw [hcard, Fintype.card_option, Fintype.card_fin, pow_succ']
  calc
    _ = ((n+1) * (bad x.1).card * q) * Fintype.card (Fin n → ZMod N)^n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ scale

end Q484.Local
