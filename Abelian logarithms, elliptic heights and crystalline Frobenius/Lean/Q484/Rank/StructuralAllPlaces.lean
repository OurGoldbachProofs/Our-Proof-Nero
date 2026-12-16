import Q484.Rank.RationalPlaces
import Q484.Rank.BasisDimension

namespace Q484.Rank
open Q484.Geometry Q484.Spread Module
open scoped Classical
noncomputable section

theorem structural_all_places (main : allPlacesAbelianLogarithm)
    {J : Type} [Fintype J] {n : ℕ} (A : AbelianVariety ℚ)
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin)) (x : J → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∃ r : ℕ, IsGreatest (Set.range (fun v : V =>
        (Matrix.of fun i j => v.val (i,j)).rank)) r ∧
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          matrixHull ℚ (fun ij : Fin n × J => basisLogMatrix A b p x ij.1 ij.2) = V ∧
          structuralRank ℚ (basisLogMatrix A b p x) = r ∧
          (basisLogMatrix A b p x).rank = r := by
  intro B
  obtain ⟨F,D,hD,hb,h⟩ := rational_places main A b x
  refine ⟨F,D,hD,hb,?_⟩
  intro V
  refine ⟨matrixSpaceRank ℚ V, ?_, ?_⟩
  · obtain ⟨v,hv,he⟩ := matrixSpaceRank_attained ℚ V
    refine ⟨⟨⟨v,hv⟩,he⟩,?_⟩
    rintro _ ⟨w,rfl⟩
    exact (matrixSpaceRank_le_iff ℚ V _).mp le_rfl w w.property
  · intro p hp
    obtain ⟨hv,hs,hr⟩ := h p
    exact ⟨basis_dimension A b p,hv,hs.trans hr,hr⟩

end
end Q484.Rank

