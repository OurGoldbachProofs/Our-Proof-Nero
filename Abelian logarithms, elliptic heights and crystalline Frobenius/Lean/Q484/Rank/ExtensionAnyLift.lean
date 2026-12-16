import Q484.Rank.AnyMultiple
import Q484.Rank.ExtensionRelations
import Q484.Rank.ExtensionPullback
import Q484.Rank.ComponentVariety
import Q484.Rank.KernelLog

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n : ℕ} {A B : AbelianVariety K}

theorem extension_any_lift (main : allPlacesUniversalLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (E : VectorExtension B) (G : VectorExtension A) (hE : E.universal)
    (f : B.variety ⟶ A.variety) [IsMonHom f] [IsClosedImmersion f.left]
    (C : E.parameters (Fin d)) (hc : E.goodParameters C)
    (D : G.parameters (Fin n)) (hg : G.goodParameters D)
    (log : G.points →+ (Fin n → L)) (hl : G.normalizedLog p D log)
    (R : G.points) (hr : (B.trivialExtension.pointMap A.trivialExtension f).range =
      componentIn (pointClosure (AddSubgroup.zmultiples (G.project (fieldSource K) R))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety)) 
    (j : E.total ⟶ G.total) [IsMonHom j] (hcomm : j ≫ G.projection = E.projection ≫ f)
    (a : ℕ) (ha : 0 < a) (Q : E.points)
    (hf : B.trivialExtension.pointMap A.trivialExtension f (E.project (fieldSource K) Q) =
      a • G.project (fieldSource K) R) :
    ∃ c : Fin n → K,
      G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0 ∧
      log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c ∧
      let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
      RingHom.ker (aeval (log R) : MvPolynomial (Fin n) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun i => (a : K)⁻¹ * c i) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log R))) = M.rank := by
  have hy := component_variety_dense_of_multiple A B f _ hr a ha _ hf
  have hz : G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0 := by
    rw [map_sub, map_nsmul, ← hf, sub_eq_zero]
    change Additive.ofMul ((Q.toMul ≫ E.projection) ≫ f) =
      Additive.ofMul ((Q.toMul ≫ j) ≫ G.projection)
    rw [Category.assoc, Category.assoc, hcomm]
  obtain ⟨c,hc'⟩ := kernel_log G D hg p (Fact.out : p.Prime).pos (local_norm p L).2.2.1 log hl _ hz
  exact ⟨c,hz,hc',extension_relations main p hd E G hE j C hc D hg
    log hl R Q hy a ha c hc'⟩

end
end Q484.Rank

