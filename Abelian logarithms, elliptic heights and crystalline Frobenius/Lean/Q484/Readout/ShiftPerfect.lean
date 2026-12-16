import Q484.Readout.ShiftResidue

namespace Q484.Readout
noncomputable section

variable {n N d : ℕ} [NeZero N] {G E : Type} [Group G] [AddCommGroup E] [DistribMulAction G E]
  (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
  (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
  (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))

theorem shiftRow_surjective : Function.Surjective (shiftRow (N := N) h) := by
  intro v
  refine ⟨(⟨(v (h.symm (.inl ()))).val, ZMod.val_lt _⟩,
    fun k => v (h.symm (.inr (none,k))), fun j k => v (h.symm (.inr (some j,k)))), ?_⟩
  funext i
  obtain ⟨t,rfl⟩ := h.symm.surjective i
  unfold shiftRow
  rw [h.apply_symm_apply]
  rcases t with ⟨⟩ | ⟨_ | j,k⟩
  · exact ZMod.natCast_zmod_val _
  · rfl
  · rfl

theorem shiftRow_eq_zero (y : FullGrid (Fin n) N) (hy : ∀ i, shiftRow h y i = 0) :
    y = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have he := hy (h.symm (.inl ()))
    rw [shiftRow, h.apply_symm_apply] at he
    change (y.1.val : ZMod N) = 0 at he
    apply Fin.ext
    change y.1.val = 0
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt y.1.isLt] using congrArg ZMod.val he
  · funext k
    have he := hy (h.symm (.inr (none,k)))
    rw [shiftRow, h.apply_symm_apply] at he
    exact he
  · funext j k
    have he := hy (h.symm (.inr (some j,k)))
    rw [shiftRow, h.apply_symm_apply] at he
    exact he

theorem shiftResidue_perfect_left (u : Fin d → ZMod N)
    (hu : ∀ y, shiftResidue label hi ho Q hf g h u y = 0) : u = 0 := by
  funext i
  obtain ⟨z,hz⟩ := shiftRow_surjective (N := N) h (Pi.single i 1)
  obtain ⟨y,hy⟩ := (fullGridPerm label hi ho Q hf g).surjective z
  simpa [shiftResidue, hy, hz, Pi.single_apply] using hu y

theorem shiftResidue_perfect_right (y : FullGrid (Fin n) N)
    (hy : ∀ u, shiftResidue label hi ho Q hf g h u y = 0) : y = 0 := by
  apply (fullGridPerm label hi ho Q hf g).injective
  have h0 := fullGridPerm_add label hi ho Q hf g 0 0
  rw [zero_add] at h0
  have hz : fullGridPerm label hi ho Q hf g 0 = 0 :=
    add_left_cancel (h0.symm.trans (add_zero _).symm)
  rw [hz]
  apply shiftRow_eq_zero h
  intro i
  simpa [shiftResidue, Pi.single_apply] using hy (Pi.single i 1)

end
end Q484.Readout
