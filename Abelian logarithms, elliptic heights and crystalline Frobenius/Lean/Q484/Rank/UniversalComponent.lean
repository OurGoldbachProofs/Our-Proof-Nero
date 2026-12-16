import Q484.Rank.ExtensionFullRank
import Q484.Rank.BostDimension
import Q484.Rank.ComplementMultiple
import Q484.Rank.AbelianSubgroup
import Q484.Rank.ExtensionComponent
import Q484.Rank.ExtensionChart


namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

set_option maxHeartbeats 1800000 in
theorem universal_component (main : allPlacesUniversalLogarithm)
    {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (classification : ∀ B : AbelianVariety K, BostDimension B)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} (G : VectorExtension A) (hG : G.universal)
    (polar : ∀ (B : AbelianVariety K) (i : B.variety ⟶ A.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety K) (φ : A.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (R : G.points)
    {n : ℕ} (D : G.parameters (Fin n)) (hg : G.goodParameters D) :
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
  obtain ⟨log,hl,_⟩ := G.exists_unique_normalizedLog (L := L) p D hg
  obtain ⟨B,i,hi,hm,hr⟩ := cyclic_component A (G.project (fieldSource K) R)
  obtain ⟨E,hE,d,C,hc⟩ := universal_chart B (classification B).classification
  obtain ⟨j,hj,hcomm⟩ := extensionLift E G i hE
  obtain ⟨a,y,ha,hf,hy⟩ := component_variety_dense A B i _ hr
  obtain ⟨Q,hQ⟩ := (main K p L hd B E hE).1 y
  subst y
  have hz : G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0 := by
    rw [map_sub, map_nsmul, ← hf, sub_eq_zero]
    change Additive.ofMul ((Q.toMul ≫ E.projection) ≫ i) =
      Additive.ofMul ((Q.toMul ≫ j) ≫ G.projection)
    rw [Category.assoc, Category.assoc, hcomm]
  obtain ⟨c,he⟩ := kernel_log G D hg p (Fact.out : p.Prime).pos (local_norm p L).2.2.1 log hl _ hz
  refine ⟨log,hl,B,i,hi,hm,hr,E,hE,d,C,hc,j,hj,hcomm,a,Q,c,ha,hy,hz,he,?_⟩
  obtain ⟨hI,hT⟩ := extension_relations main p hd E G hE j C hc D hg log hl R Q hy a ha c he
  obtain ⟨T,φ,hφ,hfin,hsur,het⟩ := polar B i hm
  obtain ⟨g,m,hg',hm',he'⟩ := complement_multiple B A T i φ
  have hrank := extension_full_rank main p hd E G i g m hm' he' hE hG j hcomm C hc D hg Q hy
  exact ⟨hI,hT,hrank.trans ((classification B).parameter_dimension E hE C hc)⟩

end
end Q484.Rank

