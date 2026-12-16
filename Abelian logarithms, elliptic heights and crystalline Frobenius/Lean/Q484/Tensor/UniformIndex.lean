import Q484.Compression.Tile

namespace Q484.Tensor
open Q484.Compression

private noncomputable def enumerateInto (X : Type) [Fintype X] {n : ℕ}
    (h : Fintype.card X ≤ n) : X ↪ Fin n where
  toFun x := Fin.castLE h (Fintype.equivFin X x)
  inj' := by
    intro x y he
    apply (Fintype.equivFin X).injective
    have hv := congrArg Fin.val he
    exact Fin.ext hv

/-- Each row contains at most r copies, all with the same label.
Rows outside the allocation have no owner. -/
theorem uniformIndex (A I : Type) [Fintype A] [Fintype I] (a r : ℕ)
    (hr : 0 < r) (ha : Fintype.card A * ((Fintype.card I + r - 1) / r) ≤ a) :
    ∃ (u : A × I ↪ Fin a × Fin r) (owner : Fin a → Option A),
      (∀ x, owner (u x).1 = some x.1) ∧
      ∀ x y, (u x).1 = (u y).1 → x.1 = y.1 := by
  classical
  let rows := tileRows (Fintype.card I) r
  let split : I ↪ Fin rows × Fin r :=
    (enumerateInto I (tileRows_cover _ _ hr)).trans finProdFinEquiv.symm.toEmbedding
  let row : A × Fin rows ↪ Fin a := enumerateInto _ (by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact ha)
  let owner : Fin a → Option A := fun j =>
    if h : ∃ z, row z = j then some (Classical.choose h).1 else none
  have howner (z : A × Fin rows) : owner (row z) = some z.1 := by
    have h : ∃ w, row w = row z := ⟨z, rfl⟩
    unfold owner
    rw [dite_eq_left h, row.injective (Classical.choose_spec h)]
  let u : A × I ↪ Fin a × Fin r :=
    { toFun := fun x => (row (x.1, (split x.2).1), (split x.2).2)
      inj' := by
        intro x y he
        have h := row.injective (congrArg Prod.fst he)
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        have h₃ := congrArg Prod.snd he
        exact Prod.ext h₁ (split.injective (Prod.ext h₂ h₃)) }
  refine ⟨u, owner, fun x => howner (x.1, (split x.2).1), ?_⟩
  intro x y he
  have h := congrArg Prod.fst (row.injective he)
  exact h

end Q484.Tensor
