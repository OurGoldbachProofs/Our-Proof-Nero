import Mathlib

namespace E949.Prep

variable {ι α : Type} [LinearOrder α]

structure Matrix (ι α : Type) [LinearOrder α] where
  verts : Set ι
  side : Set (Set ι × α)
  col : ι → ι → α
  finiteV : verts.Finite
  finiteS : side.Finite
  symm : ∀ i j, col i j = col j i
  bound : ∀ Y ∈ side, ∀ i ∈ verts, ∀ j ∈ verts, i ≠ j →
    i ∈ Y.1 → j ∈ Y.1 → col i j < Y.2

namespace Matrix
variable (q s : Matrix ι α)

def Extends (p q : Matrix ι α) : Prop :=
  q.verts ⊆ p.verts ∧ q.side ⊆ p.side ∧
    ∀ i ∈ q.verts, ∀ j ∈ q.verts, i ≠ j → p.col i j = q.col i j

open scoped Classical in
noncomputable def merged (c : α) (i j : ι) :=
  if i ∈ q.verts ∧ j ∈ q.verts then q.col i j
  else if i ∈ s.verts ∧ j ∈ s.verts then s.col i j else c

theorem merged_symm (c : α) (i j : ι) : merged q s c i j = merged q s c j i := by
  unfold merged
  rw [q.symm i j,s.symm i j]
  split_ifs <;> tauto

variable {q s}

/-- A reflected condition on X extends the finite trace and avoids the
low-rank side sets of the outer condition away from that trace. -/
structure Reflects (q s : Matrix ι α) (X : Set ι) (ζ : α) : Prop where
  inside : s.verts ⊆ X
  trace : ∀ i ∈ q.verts, i ∈ X → i ∈ s.verts
  sideIn : ∀ Y ∈ s.side, Y.1 ⊆ X
  agree : ∀ i ∈ q.verts, ∀ j ∈ q.verts, i ≠ j → i ∈ X → j ∈ X → s.col i j = q.col i j
  small : ∀ i ∈ s.verts, ∀ j ∈ s.verts, i ≠ j → s.col i j < ζ
  avoid : ∀ Y ∈ q.side, Y.2 < ζ → ∀ i ∈ s.verts, i ∈ Y.1 → i ∈ q.verts

variable {X : Set ι} {ζ : α}

theorem Reflects.right (h : Reflects q s X ζ) (c : α)
    {i j : ι} (hi : i ∈ s.verts) (hj : j ∈ s.verts) (ne : i ≠ j) :
    merged q s c i j = s.col i j := by
  unfold merged
  split
  · next hx => exact (h.agree i hx.1 j hx.2 ne (h.inside hi) (h.inside hj)).symm
  · exact ite_eq_left ⟨hi,hj⟩

theorem Reflects.valid (h : Reflects q s X ζ) {c : α} (hc : c < ζ) :
    ∀ Y ∈ q.side ∪ s.side, ∀ i ∈ q.verts ∪ s.verts, ∀ j ∈ q.verts ∪ s.verts,
      i ≠ j → i ∈ Y.1 → j ∈ Y.1 → merged q s c i j < Y.2 := by
  rintro Y (hq|hs) i hi j hj ne iy jy
  · unfold merged
    split
    · next hx => exact q.bound Y hq i hx.1 j hx.2 ne iy jy
    · next hx =>
        have ge : ζ ≤ Y.2 := by
          by_contra! lt
          exact hx ⟨hi.elim id (fun a => h.avoid Y hq lt i a iy),
            hj.elim id (fun a => h.avoid Y hq lt j a jy)⟩
        split
        · next hy => exact (h.small i hy.1 j hy.2 ne).trans_le ge
        · exact hc.trans_le ge
  · have a := hi.elim (fun t => h.trace i t (h.sideIn Y hs iy)) id
    have b := hj.elim (fun t => h.trace j t (h.sideIn Y hs jy)) id
    rw [h.right c a b ne]
    exact s.bound Y hs i a j b ne iy jy

theorem Reflects.amalgamate (h : Reflects q s X ζ) {c : α} (hc : c < ζ) :
    ∃ p : Matrix ι α, p.Extends q ∧ p.Extends s ∧
    p.verts = q.verts ∪ s.verts ∧ p.side = q.side ∪ s.side ∧
    ∀ i ∈ q.verts, i ∉ X → ∀ j ∈ s.verts, j ∉ q.verts → p.col i j = c := by
  refine ⟨⟨_,_,merged q s c,q.finiteV.union s.finiteV,q.finiteS.union s.finiteS,
    merged_symm q s c,h.valid hc⟩, ⟨Set.subset_union_left,Set.subset_union_left,?_⟩,
    ⟨Set.subset_union_right,Set.subset_union_right,?_⟩,rfl,rfl,?_⟩
  · intro i hi j hj _
    exact ite_eq_left ⟨hi,hj⟩
  · intro i hi j hj ne
    exact h.right c hi hj ne
  · intro i _ hi j _ hj
    have his : i ∉ s.verts := fun he => hi (h.inside he)
    change merged q s c i j = c
    simp [merged,his,hj]

#print axioms Reflects.amalgamate
end Matrix
end E949.Prep

