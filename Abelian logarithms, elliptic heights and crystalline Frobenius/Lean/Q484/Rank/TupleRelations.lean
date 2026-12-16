import Q484.Rank.TupleLog
import Q484.Rank.TangentMono
import Q484.Rank.AffineRelations

namespace Q484.Rank
open CategoryTheory Q484.Geometry MvPolynomial
open scoped Classical CategoryTheory.MonObj Matrix
noncomputable section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n : ℕ}

theorem tuple_relations (main : allPlacesAbelianLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (B A : AbelianVariety K) (f : B.variety ⟶ A.variety) [IsMonHom f] [Mono f.left]
    (C : B.parameters (Fin d)) (hc : B.goodParameters C)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (log : A.points →+ (Fin n → L)) (hl : A.normalizedLog p D log)
    (x : A.points) (y : B.points) (hy : B.cyclicDense y)
    (a : ℕ) (ha : 0 < a) (hf : B.trivialExtension.pointMap A.trivialExtension f y = a • x) :
    let M := B.trivialExtension.coordinateMatrix C (B.trivial_goodParameters C hc)
      (D.pull f (MonObj.one_comp (X := fieldSource K) f))
    RingHom.ker (aeval (log x) : MvPolynomial (Fin n) K →ₐ[K] L) =
      Ideal.span (affineEquation (0 : Fin n → K) '' {v | v ᵥ* M = 0}) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log x))) = d := by
  intro M
  obtain ⟨u,hu,he⟩ := tuple_log main p hd B A f C hc D hg log hl x y hy a ha hf
  obtain ⟨hI,hT⟩ := linear_relations M (log x) u hu he
  have hM : M.rank = d := tangentMono_rank B A f C hc D hg
  exact ⟨hI, by rwa [hM] at hT⟩

end
end Q484.Rank
