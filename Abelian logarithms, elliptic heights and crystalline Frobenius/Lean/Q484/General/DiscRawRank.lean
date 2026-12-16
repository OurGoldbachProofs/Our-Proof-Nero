import Q484.General.FieldDeletedRaw

namespace Q484.General
open Q484.Smooth Q484.Arch Q484.Local

variable {D G F K U : Type} [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]
    [Field F] [Field K] {l : ℕ}
    (order : ℕ) (idx : D × G ≃ G × ↥(jetIndices l order))
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (σ : F →+* K) (Φ : Equiv.Perm G) (keep : G → Prop) [DecidablePred keep]
    (a : U → G → (Fin l → ℕ) → F)

include hidx in
theorem disc_raw_rank_of_eq (val fallback : U → G → (Fin l → ℕ) → K)
    (hv : ∀ u y, keep (Φ y) → ∀ j, val u y j = σ (a u y j))
    (U₀ : Matrix (D × G) (D × G) F) (u : U) :
    let raw := shiftedJet (jetIndices l order) idx 1 (a u)
    let original := shiftedJet (jetIndices l order) idx
      (Φ.trans ((1 : Equiv.Perm G).trans Φ.symm))
      (fun y j => if keep (Φ y) then val u y j else fallback u y j)
    ((raw * U₀).map σ - original).rank ≤
      (Finset.univ.filter (fun y => ¬ keep (Φ y))).card * Fintype.card D + (1 - U₀).rank := by
  intro raw original
  apply wordLocalCost
  let bad := Finset.univ.filter (fun y => ¬ keep (Φ y))
  let cols := (Finset.univ (α := D)) ×ˢ bad
  have hc : cols.card = bad.card * Fintype.card D := by simp [cols, Nat.mul_comm]
  change _ ≤ bad.card * Fintype.card D
  rw [← hc]
  apply offBox_rank
  rintro ⟨k,y⟩ hn i
  have hy : keep (Φ y) := by
    by_contra h
    exact hn (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩⟩)
  rw [Matrix.sub_apply, Matrix.map_apply]
  simp only [raw, original, shiftedJet, Matrix.of_apply, hidx, Equiv.trans_apply,
    Equiv.Perm.one_apply, Equiv.symm_apply_apply, if_pos hy, hv u y hy]
  split <;> simp

include hidx in
theorem disc_raw_rank (fallback : U → G → (Fin l → ℕ) → K)
    (U₀ : Matrix (D × G) (D × G) F) (u : U) :
    let raw := shiftedJet (jetIndices l order) idx 1 (a u)
    let original := shiftedJet (jetIndices l order) idx
      (Φ.trans ((1 : Equiv.Perm G).trans Φ.symm))
      (fun y j => if keep (Φ y) then σ (a u y j) else fallback u y j)
    ((raw * U₀).map σ - original).rank ≤
      (Finset.univ.filter (fun y => ¬ keep (Φ y))).card * Fintype.card D + (1 - U₀).rank :=
  disc_raw_rank_of_eq order idx hidx σ Φ keep a (fun v y j => σ (a v y j))
    fallback (fun _ _ _ _ => rfl) U₀ u

end Q484.General
