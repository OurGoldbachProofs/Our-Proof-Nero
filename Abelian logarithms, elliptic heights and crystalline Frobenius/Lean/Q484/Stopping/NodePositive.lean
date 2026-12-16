import Q484.Smooth.SliceDimension

namespace Q484.Stopping
open Q484.Smooth

theorem node_positive {H n N s m d : ℕ} {X G I : Type}
    [Fintype X] [Nonempty G] [Nonempty (sliceData H n N s)]
    (hm : 0 < m) (data : Fin d ≃ sliceData H n N s)
    (e : X ≃ Fin H × (I → Fin m × G)) :
    0 < H ∧ 0 < d ∧ 0 < Fintype.card X := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (sliceData H n N s))
  obtain ⟨g⟩ := (inferInstance : Nonempty G)
  exact ⟨(Nat.zero_le u.1.val).trans_lt u.1.isLt,
    (Nat.zero_le (data.symm u).val).trans_lt (data.symm u).isLt,
    Fintype.card_pos_iff.mpr ⟨e.symm (u.1, fun _ => (⟨0,hm⟩,g))⟩⟩

end Q484.Stopping
