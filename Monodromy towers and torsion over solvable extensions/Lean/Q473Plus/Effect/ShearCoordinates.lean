import Q473Plus.Effect.Adapted
import Q473Plus.Effect.SplitShort

namespace Q473Plus.Effect.Coleman
open Q473.Polar
variable {X : Type*} [AddCommGroup X] [Module ℚ X] {i n : ℕ}

theorem shear_coordinates (L : AddSubgroup X) [Module.Finite ℤ L] (S : Submodule ℚ X)
    (proper : ∃ x ∈ L, x ∉ S)
    (one : X) (hl : one ∈ L) (hs : one ∈ S)
    (Z : L → X × X →+ X × X)
    (stable : ∀ z, ∀ x ∈ L.prod L, Z z x ∈ L.prod L)
    (entry : ∀ z : L, (Z z (0,one)).1 = z.val)
    (a : (Fin n → ℤ) ≃+ (L.prod L))
    (b : (Fin (2*i) → ℤ) ≃+ (L.prod L ⊓ (S.prod S).toAddSubgroup : AddSubgroup (X × X))) :
    ∃ (z : L) (D : IntersectionCoordinates i) (α : (Fin D.n → ℤ) →+ X × X)
      (β : (Fin (2*i) → ℤ) →+ X × X),
      Function.Injective α ∧ Function.Injective β ∧
      (∀ x, x ∈ L.prod L ↔ ∃ u, α u = x) ∧
      (∀ x, x ∈ L.prod L ⊓ (S.prod S).toAddSubgroup ↔ ∃ u, β u = x) ∧
      (∀ x, α (D.j x) = β x) ∧ (∀ x, α (D.Z x) = Z z (β x)) := by
  obtain ⟨⟨π,hπ⟩,⟨φ,z,hφ,hz⟩⟩ := split_short L S proper
  let E := L.prod L
  let O := E ⊓ (S.prod S).toAddSubgroup
  let fst : E →+ L := ((AddMonoidHom.fst X X).comp E.subtype).codRestrict L
    (fun x => x.property.1)
  let snd : E →+ L := ((AddMonoidHom.snd X X).comp E.subtype).codRestrict L
    (fun x => x.property.2)
  let k := (L ⊓ S.toAddSubgroup : AddSubgroup X).subtype.comp π
  let re : E →+ O := ((k.comp fst).prod (k.comp snd)).codRestrict O
    (fun x => ⟨⟨(π (fst x)).property.1,(π (snd x)).property.1⟩,
      ⟨(π (fst x)).property.2,(π (snd x)).property.2⟩⟩)
  let test : O := ⟨(0,one),⟨⟨L.zero_mem,hl⟩,⟨S.zero_mem,hs⟩⟩⟩
  refine ⟨z,adapted_coordinates E O inf_le_left (Z z) (stable z) a b re ?_
    (φ.comp fst) ?_ test ?_⟩
  · intro x
    apply Subtype.ext
    exact Prod.ext (hπ ⟨x.val.1,x.property.1.1⟩ x.property.2.1)
      (hπ ⟨x.val.2,x.property.1.2⟩ x.property.2.2)
  · intro x
    exact hφ ⟨x.val.1,x.property.1.1⟩ x.property.2.1
  · exact (congrArg φ (show fst ⟨Z z test.val,stable z _ test.property.1⟩ = z from
      Subtype.ext (entry z))).trans hz

end Q473Plus.Effect.Coleman
