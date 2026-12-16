import Q484.Tubes.VeroneseOpen
import Q484.Projection.TotalAlgebra
import Q484.Projection.TotalValues

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection
open Q484.Projection.ProjectiveChart MvPolynomial
namespace Q484.Main
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 3500

/-- The same finite presentation is used for the complex estimates and
the nonarchimedean bounds. Only the original affine chart contains the
origin by construction. No such condition is imposed on the discriminant. -/
theorem common_chart {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
    (E : VectorExtension A) (projective : ProjectiveEmbedding A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K) (i : Fin n),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      pointSupport A.variety A.origin ∈ e ⁻¹ᵁ U K i ∧
      ∃ (hV : IsAffineOpen (e ⁻¹ᵁ U K i))
        (s : (e ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
        (hs : s ≫ E.projection.left = (e ⁻¹ᵁ U K i).ι)
        (q : poly K i →ₐ[K] Γ(A.variety.left,e ⁻¹ᵁ U K i)),
        Function.Surjective q ∧ (∀ p, q p = e.app (U K i) (chartEquiv K i p)) ∧
        ∃ (a b : ℕ) (t : Fin a → Γ(A.variety.left,e ⁻¹ᵁ U K i))
          (w : Fin b → Γ(A.variety.left,e ⁻¹ᵁ U K i)) (δ : Γ(A.variety.left,e ⁻¹ᵁ U K i)),
          δ ≠ 0 ∧ Dense (A.variety.left.basicOpen δ : Set A.variety.left) ∧
          SectionBounds K (fun j => q (X j)) t w δ ∧
          Function.Surjective (aeval (R := K) (localizedFamily δ t w)) ∧
          IsAffineOpen (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) ∧
          Function.Surjective (aeval (R := K) (totalCoords E hV δ s hs (localizedFamily δ t w))) ∧
          ∃ f : A.variety.left ⟶ space (Veronese.Coord (Fin n)) K, IsClosedImmersion f ∧
            f ≫ projection (Veronese.Coord (Fin n)) K = A.variety.hom ∧
            f ⁻¹ᵁ U K none = A.variety.left.basicOpen δ ∧ Nonempty (f ⁻¹ᵁ U K none) := by
  obtain ⟨n,e,i,hc,he,hi,hV,alg,_,_,hbase,⟨s,hs⟩,q,hq,happ,pres⟩ :=
    fixed_coordinates E projective
  have heq := @eq_sectionAlgebra K _ A.variety _ hV alg hbase
  subst alg
  obtain ⟨a,b,t,w,δ,hδ,_,hdense,hgen,hbounds,f,closed,hf,hu,hn⟩ :=
    Q484.Tubes.veronese_open (A := A) (V := e ⁻¹ᵁ U K i) e he i q pres
  obtain ⟨x,hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hn
  exact ⟨n,e,i,hc,he,hi,hV,s,hs,q,hq,happ,a,b,t,w,δ,hδ,hdense,hbounds,hgen,
    total_affine_basic E hV δ,totalCoords_surjective E hV δ s hs (localizedFamily δ t w) hgen,
    f,closed,hf,hu,⟨⟨x,hx⟩⟩⟩

end
end Q484.Main

