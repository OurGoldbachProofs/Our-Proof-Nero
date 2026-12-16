import Q484.Rank.TupleRelations
import Q484.Rank.ComponentVariety

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n : ℕ}

theorem component_relations (main : allPlacesAbelianLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (B A : AbelianVariety K) (f : B.variety ⟶ A.variety) [IsMonHom f] [IsClosedImmersion f.left]
    (C : B.parameters (Fin d)) (hc : B.goodParameters C)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (log : A.points →+ (Fin n → L)) (hl : A.normalizedLog p D log)
    (x : A.points) (hr : (B.trivialExtension.pointMap A.trivialExtension f).range =
      componentIn (pointClosure (AddSubgroup.zmultiples x)
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety)) :
    let M := B.trivialExtension.coordinateMatrix C (B.trivial_goodParameters C hc)
      (D.pull f (MonObj.one_comp (X := fieldSource K) f))
    RingHom.ker (aeval (log x) : MvPolynomial (Fin n) K →ₐ[K] L) =
      Ideal.span (affineEquation (0 : Fin n → K) '' {v | v ᵥ* M = 0}) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log x))) = d := by
  obtain ⟨a,y,ha,hf,hy⟩ := component_variety_dense A B f x hr
  exact tuple_relations main p hd B A f C hc D hg log hl x y hy a ha hf

end
end Q484.Rank
