import Q484.Signed.AdaptedBasis
import Q484.Signed.DirectionBasis

namespace Q484.Signed

open Module Submodule
open scoped Matrix Classical

variable {K E L : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]

noncomputable def adaptedDirection {ι : Type*} [Fintype ι] (s : Set ι)
    (x : ι ⊕ Sym2 ι → L) (M : Matrix s s L) (u : Bool) : L :=
  directionDet (Mᵀ * (Matrix.of fun i j : s => x (.inr s(i.val,j.val))) * M)
    (Mᵀ *ᵥ (fun i : s => x (.inl i.val))) u

private theorem adaptedDirection_out {ι : Type*} [Fintype ι] {s t : Set ι}
    (ht : ¬ t ⊆ s) (x : ι ⊕ Sym2 ι → L) (hi : AlgebraicIndependent K x)
    (M : Matrix s s L) (N : Matrix t t L) (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    adaptedDirection s x M false * adaptedDirection t x N true ≠
      adaptedDirection s x M true * adaptedDirection t x N false := by
  obtain ⟨i, hit, his⟩ := Set.not_subset.mp ht
  let es : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let et : t ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hout : ∀ j, es j ≠ et ⟨i, hit⟩ := by
    intro j he
    change j.val = i at he
    exact his (he ▸ j.property)
  have hr := block_direction_ne_after_change es et ⟨i, hit⟩ hout x hi M N hM hN
  exact hr

private theorem adaptedDirection_ne {ι : Type*} [Fintype ι] (s t : Set ι)
    (hst : s ≠ t) (x : ι ⊕ Sym2 ι → L) (hi : AlgebraicIndependent K x)
    (M : Matrix s s L) (N : Matrix t t L) (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    adaptedDirection s x M false * adaptedDirection t x N true ≠
      adaptedDirection s x M true * adaptedDirection t x N false := by
  by_cases h : t ⊆ s
  · have hs : ¬ s ⊆ t := fun h' => hst (Set.Subset.antisymm h' h)
    have hr := adaptedDirection_out (s := t) (t := s) hs x hi N M hN hM
    intro he
    exact hr ((mul_comm _ _).trans (he.symm.trans (mul_comm _ _)))
  · exact adaptedDirection_out (s := s) (t := t) h x hi M N hM hN

def adaptedDirectionsDistinct {ι : Type*} [Fintype ι] (s t : Set ι)
    (x : ι ⊕ Sym2 ι → L) : Prop :=
  ∀ (M : Matrix s s L) (N : Matrix t t L), M.det ≠ 0 → N.det ≠ 0 →
    adaptedDirection s x M false * adaptedDirection t x N true ≠
    adaptedDirection s x M true * adaptedDirection t x N false

theorem adaptedDirectionsDistinct_of_ne {ι : Type*} [Fintype ι] (s t : Set ι)
    (hst : s ≠ t) (x : ι ⊕ Sym2 ι → L) (hi : AlgebraicIndependent K x) :
    adaptedDirectionsDistinct s t x :=
  adaptedDirection_ne s t hst x hi

/-- Distinct subspaces have different regulator directions after arbitrary
invertible changes within the two adapted blocks. The input supplies
joint independence in each simultaneous adapted basis. -/
theorem subspace_direction_ne (U V : Submodule K E) (hne : U ≠ V)
    (x : Basis (Fin (finrank K E)) K E →
      Fin (finrank K E) ⊕ Sym2 (Fin (finrank K E)) → L)
    (hi : ∀ (b : Basis (Fin (finrank K E)) K E) (s t : Set (Fin (finrank K E))), span K (b '' s) = U → span K (b '' t) = V →
      AlgebraicIndependent K (x b)) :
    ∃ (b : Basis (Fin (finrank K E)) K E) (s t : Set (Fin (finrank K E))),
      span K (b '' s) = U ∧ span K (b '' t) = V ∧
      adaptedDirectionsDistinct s t (x b) := by
  obtain ⟨b, s, t, hs, ht⟩ := simultaneous_adapted_basis U V
  refine ⟨b, s, t, hs, ht, ?_⟩
  have hst : s ≠ t := by
    intro he
    rw [he] at hs
    exact hne (hs.symm.trans ht)
  exact adaptedDirectionsDistinct_of_ne s t hst (x b) (hi b s t hs ht)

end Q484.Signed
