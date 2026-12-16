import Q484.Rank.UniversalComponent
import Q484.Rank.UniversalPower
import Q484.Rank.PowerExistence
import Q484.Rank.ExtensionFullRank
import Q484.Rank.BostDimension
import Q484.Rank.ComplementMultiple
import Q484.Rank.AbelianSubgroup
import Q484.Rank.ExtensionComponent
import Q484.Rank.ExtensionChart


namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

set_option maxHeartbeats 1800000 in
theorem universal_tuple (main : allPlacesUniversalLogarithm)
    {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (classification : ∀ B : AbelianVariety K, BostDimension B)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (polar : ∀ (A B : AbelianVariety K) (i : B.variety ⟶ A.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety K) (φ : A.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    {I : Type} [Fintype I] {H : AbelianVariety K}
    (F : VectorExtension H) (hF : F.universal) (x : I → F.points) :
    ∃ (A : AbelianVariety K) (π : I → (A.variety ⟶ H.variety)),
      (∀ i, IsMonHom (π i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : I => H.variety) A.variety π)) ∧
    ∃ (G : VectorExtension A), G.universal ∧
    ∃ q : I → (G.total ⟶ F.total), (∀ i, IsMonHom (q i)) ∧
      (∀ i, q i ≫ F.projection = G.projection ≫ π i) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : I => F.total) G.total q)) ∧
    ∃ R : G.points, (∀ i, R.toMul ≫ q i = (x i).toMul) ∧
    ∃ (n : ℕ) (D : G.parameters (Fin n)), G.goodParameters D ∧
    ∃ (log : G.points →+ (Fin n → L)), G.normalizedLog p D log ∧
    ∃ (B : AbelianVariety K) (i : B.variety ⟶ A.variety) (_ : IsMonHom i),
    IsClosedImmersion i.left ∧ (B.trivialExtension.pointMap A.trivialExtension i).range =
      componentIn (pointClosure (AddSubgroup.zmultiples (G.project (fieldSource K) R))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety) ∧
    ∃ (E : VectorExtension B), E.universal ∧
    ∃ (d : ℕ) (C : E.parameters (Fin d)) (hc : E.goodParameters C)
      (j : E.total ⟶ G.total) (_ : IsMonHom j), j ≫ G.projection = E.projection ≫ i ∧
    ∃ (a : ℕ) (Q : E.points) (c : Fin n → K), 0 < a ∧ B.cyclicDense (E.project (fieldSource K) Q) ∧
      G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0 ∧
      log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c ∧
      let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
      RingHom.ker (aeval (log R) : MvPolynomial (Fin n) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun i => (a : K)⁻¹ * c i) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log R))) = M.rank ∧
      M.rank = 2 * Module.finrank K (lieSpace B.variety B.origin) := by
  obtain ⟨A,π,hπ,⟨h⟩⟩ := existsAbelianPower H I
  obtain ⟨G,hG,n,D,hg⟩ := universal_chart A (classification A).classification
  obtain ⟨q,hq,hcomm,⟨hq'⟩⟩ := universalPower F G π h hF hG
  let R : G.points := Additive.ofMul (Fan.IsLimit.lift hq' (fun i => (x i).toMul))
  exact ⟨A,π,hπ,⟨h⟩,G,hG,q,hq,hcomm,⟨hq'⟩,R,
    fun i => Fan.IsLimit.fac hq' (fun j => (x j).toMul) i,n,D,hg,
    universal_component main classification p hd G hG (polar A) R D hg⟩

end
end Q484.Rank
