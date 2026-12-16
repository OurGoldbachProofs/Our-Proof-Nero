import Q484.Rank.AbelianSubgroup
import Q484.Rank.ComponentRelations
import Q484.Rank.LieDimension
import Q484.Geometry.ChartExistence

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
attribute [local instance] schemePointZariski

/-- The component and its parameters can be chosen before the prime and the embedding. -/
theorem arbitrary_component_relations {K : Type} [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety K) (x : A.points) :
    ∃ (B : AbelianVariety K) (f : B.variety ⟶ A.variety) (_ : IsMonHom f),
      IsClosedImmersion f.left ∧
      (B.trivialExtension.pointMap A.trivialExtension f).range =
        componentIn (pointClosure (AddSubgroup.zmultiples x)
          (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
          (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety) ∧
      ∃ (d : ℕ) (C : B.parameters (Fin d)) (hc : B.goodParameters C),
        d = Module.finrank K (lieSpace B.variety B.origin) ∧
        ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
          [CompleteSpace L] [IsAlgClosed L] [Algebra K L] [NormedAlgebra ℚ_[p] L],
          Dense {z : L | IsAlgebraic ℚ_[p] z} →
          ∀ (n : ℕ) (D : A.parameters (Fin n)), A.goodParameters D →
          ∀ log : A.points →+ (Fin n → L), A.normalizedLog p D log →
          let M := B.trivialExtension.coordinateMatrix C (B.trivial_goodParameters C hc)
            (D.pull f (MonObj.one_comp (X := fieldSource K) f))
          RingHom.ker (aeval (log x) : MvPolynomial (Fin n) K →ₐ[K] L) =
            Ideal.span (affineEquation (0 : Fin n → K) '' {v | v ᵥ* M = 0}) ∧
          Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log x))) =
            Module.finrank K (lieSpace B.variety B.origin) := by
  obtain ⟨B,f,hf,hclosed,hr⟩ := cyclic_component A x
  obtain ⟨d,C,hc⟩ := B.exists_goodParameters
  have hdim : d = Module.finrank K (lieSpace B.variety B.origin) := by
    simpa only [Fintype.card_fin] using card_eq_lie_finrank B C hc
  refine ⟨B,f,hf,hclosed,hr,d,C,hc,hdim,?_⟩
  intro p hp L hL hzero hcomplete halg hKL hnorm hd n D hg log hl
  obtain ⟨he,ht⟩ := component_relations main p hd B A f C hc D hg log hl x hr
  exact ⟨he,ht.trans (congrArg (fun m : ℕ => (m : Cardinal)) hdim)⟩

end Q484.Rank
