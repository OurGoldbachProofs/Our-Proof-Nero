import Q484.AddSection.StandardSection

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Projection.ProjectiveChart

namespace Q484.AddChange

variable {K I : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    {X : Over (Spec (.of K))} (u : X ⟶ E.total) (q : X ⟶ standardObject A e i)

/-- A family whose projection factors through a standard chart lies
entirely in the inverse image of that chart. -/
theorem standard_preimage_top (h : u ≫ E.projection = q ≫ standardMap A e i) :
    u.left ⁻¹ᵁ (E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i)) = ⊤ := by
  have he : u.left ≫ E.projection.left = q.left ≫ (standardMap A e i).left :=
    congrArg (fun f : X ⟶ A.variety => f.left) h
  have ht : (standardMap A e i).left ⁻¹ᵁ (e ⁻¹ᵁ U K i) = ⊤ :=
    ((affine_U K i).preimage e).fromSpec_preimage_self
  rw [← Scheme.Hom.comp_preimage, he, Scheme.Hom.comp_preimage,
    ht, Scheme.Hom.preimage_top]

theorem standard_preimage_of_le (h : u ≫ E.projection = q ≫ standardMap A e i)
    (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V) :
    u.left ⁻¹ᵁ V = ⊤ := by
  apply top_unique
  refine (standard_preimage_top E e i u q h).ge.trans ?_
  exact fun _ hx => hV hx

end Q484.AddChange
