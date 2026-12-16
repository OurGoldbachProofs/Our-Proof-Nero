import Q484.Readout.GridTube

namespace Q484.Readout
variable {n N : ℕ} [NeZero N] {G : Type}

theorem archBadRows (points : Fin N → (Fin n → ZMod N) → G)
    (grid : Fin N → Equiv.Perm (Fin n → ZMod N))
    (bad : Fin N → Finset (Fin n → ZMod N)) (good : G → Prop)
    (hgood : ∀ t y, y ∉ bad t → good (points t y)) :
    ∃ bad' : Fin N → Finset (Fin n → ZMod N), (∀ t, (bad' t).card = (bad t).card) ∧
      ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad' x.1 → (∀ j, x.2.2 j ∉ bad' 0) →
        ∀ a : Option (Fin n), good (match a with
          | none => points x.1 (grid x.1 x.2.1)
          | some j => points 0 (grid 0 (x.2.2 j))) := by
  have h (t : Fin N) (y : Fin n → ZMod N)
      (hy : y ∉ (bad t).map (grid t).symm.toEmbedding) : good (points t (grid t y)) :=
    hgood t _ fun hm => hy (Finset.mem_map.mpr ⟨grid t y, hm, (grid t).symm_apply_apply y⟩)
  refine ⟨fun t => (bad t).map (grid t).symm.toEmbedding, fun _ => by rw [Finset.card_map], ?_⟩
  intro x hx hj a
  cases a with
  | none => exact h x.1 x.2.1 hx
  | some j => exact h 0 (x.2.2 j) (hj j)

theorem archBadGridBlock [AddCommGroup G] (Q : G) (label : (Fin n → ZMod N) →+ G)
    (points : Fin N → (Fin n → ZMod N) → G)
    (grid : Fin N → Equiv.Perm (Fin n → ZMod N))
    (he : ∀ (t : Fin N) y, t.val • Q + label y = points t (grid t y))
    (bad : Fin N → Finset (Fin n → ZMod N)) (good : G → Prop)
    (hgood : ∀ t y, y ∉ bad t → good (points t y)) :
    ∃ bad' : Fin N → Finset (Fin n → ZMod N), (∀ t, (bad' t).card = (bad t).card) ∧
      ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad' x.1 → (∀ j, x.2.2 j ∉ bad' 0) →
        ∀ a : Option (Fin n), good (gridBlock Q label x a) := by
  obtain ⟨b,hb,h⟩ := archBadRows points grid bad good hgood
  refine ⟨b,hb,?_⟩
  intro x hx hj a
  cases a with
  | none => simpa only [gridBlock, he] using h x hx hj none
  | some j => simpa [gridBlock, ← he] using h x hx hj (some j)

end Q484.Readout
