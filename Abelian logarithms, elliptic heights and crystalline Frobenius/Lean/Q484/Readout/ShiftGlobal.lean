import Q484.Readout.ShiftDualGrid

namespace Q484.Readout
open Q484.Main
noncomputable section
open scoped Fin.CommRing

variable {n N d : ℕ} [NeZero N] {G E : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))

def shiftLetter : Fin d ≃ Letter (Fin n) := h.trans {
  toFun := fun
    | .inl a => .inl a
    | .inr (none, i) => .inr (.inl i)
    | .inr (some j, i) => .inr (.inr (i, j))
  invFun := fun
    | .inl a => .inl a
    | .inr (.inl i) => .inr (none, i)
    | .inr (.inr (i, j)) => .inr (some j, i)
  left_inv := by rintro (a | ⟨_ | j, i⟩) <;> rfl
  right_inv := by rintro (a | i | ⟨i, j⟩) <;> rfl }

theorem shiftRow_global (x : FullGrid (Fin n) N) (i : Fin d) :
    shiftRow h x i = globalRow x.1.val x.2.1 x.2.2 (shiftLetter h i) := by
  unfold shiftRow shiftLetter
  rw [Equiv.trans_apply]
  rcases h i with _ | ⟨_ | j, k⟩ <;> rfl

theorem shiftGridMatrix_global (i j : Fin d) :
    shiftGridMatrix label hi ho Q hf g h i j =
      globalLetter label hi ho Q hf g (Pi.single (shiftLetter h j) 1) (shiftLetter h i) := by
  let x : FullGrid (Fin n) N :=
    ((shiftQ h N).symm (Multiplicative.ofAdd (Pi.single j 1))).toAdd
  have hx : shiftRow h x = Pi.single j 1 := congrArg Multiplicative.toAdd
    ((shiftQ h N).apply_symm_apply (Multiplicative.ofAdd (Pi.single j 1)))
  have hz : globalRow x.1.val x.2.1 x.2.2 = Pi.single (shiftLetter h j) 1 := by
    funext k
    obtain ⟨l, rfl⟩ := (shiftLetter h).surjective k
    rw [← shiftRow_global, hx]
    simp [Pi.single_apply]
  change shiftTransport label hi ho Q hf g h (Pi.single j 1) i = _
  rw [← hx, shiftTransport_apply, shiftRow_global, ← hz, globalLetter_fullGridPerm]

end
end Q484.Readout
