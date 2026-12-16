import Q484.Rank.AbelianSubgroup
import Q484.Rank.ExtensionComponent
import Q484.Rank.ExtensionChart
import Q484.Rank.JointToricRank

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Mixed MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

set_option maxHeartbeats 1800000 in
theorem arbitrary_joint (main : allPlacesMixedLogarithm)
    {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (classification : ∀ B : AbelianVariety K, VectorExtension.BostClassification B)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} (G : VectorExtension A) (R : G.points)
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
    ∀ {t : ℕ} (u : Kˣ), (u : K) = p → ∀ (α : Fin t → Kˣ) (f : Kˣ →* Multiplicative L),
      NormalizedLog p (algebraMap K L) f →
    let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
    let w := fun i => (f (α i)).toAdd
    RingHom.ker (aeval (Sum.elim (log R) w) : MvPolynomial (Fin n ⊕ Fin t) K →ₐ[K] L) =
      Ideal.span (rename Sum.inl '' (affineEquation (fun i => (a : K)⁻¹ * c i) ''
        {v | v ᵥ* M = 0}) ∪ rename Sum.inr '' ((fun v : Fin t → ℤ =>
          affineEquation (0 : Fin t → K) (fun i => (v i : K))) ''
            {v | ∃ (r : ℕ) (m : ℤ), 0 < r ∧ (∏ i, α i ^ v i) ^ r = u ^ m})) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim (log R) w))) =
      ↑(M.rank + toricRank f α) := by
  obtain ⟨log,hl,_⟩ := G.exists_unique_normalizedLog (L := L) p D hg
  obtain ⟨B,i,hi,hm,hr⟩ := cyclic_component A (G.project (fieldSource K) R)
  obtain ⟨E,hE,d,C,hc⟩ := universal_chart B (classification B)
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
  intro t u hu α f hnf
  exact joint_toric_rank main p hd E G hE j C hc D hg log hl R Q hy a ha c he u hu α f hnf

end
end Q484.Rank
