import Q484.Rank.FamilyGeometry
import Q484.Rank.TupleMono

namespace Q484.Rank
open CategoryTheory Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section

/-- The same connected cyclic closure and tangent inclusion work at all places. -/
theorem tuple_all_places (main : allPlacesAbelianLogarithm)
    {K J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] (A : AbelianVariety K) (x : J → A.points) {n : ℕ}
    (D : A.parameters (Fin n)) (hg : A.goodParameters D) :
    ∃ F : FamilyGeometry A x, ∀ (p : ℕ) [Fact p.Prime]
      (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
      [Algebra K L] [NormedAlgebra ℚ_[p] L], Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∃ log : A.points →+ (Fin n → L), A.normalizedLog p D log ∧
      let Y := Matrix.of (fun i j => log (x j) i)
      let T := F.columns D
      let M := Matrix.of (fun ij s => T s ij)
      let y := fun ij : Fin n × J => Y ij.1 ij.2
      RingHom.ker (aeval y : MvPolynomial (Fin n × J) K →ₐ[K] L) =
        Ideal.span (affineEquation (0 : Fin n × J → K) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = F.d ∧
      structuralRank K Y = Y.rank ∧ Y.rank = matrixSpaceRank K (Submodule.span K (Set.range T)) ∧
      structuralRank ℚ Y = matrixSpaceRank K (conjugateSpan (Submodule.span K (Set.range T))) := by
  obtain ⟨F⟩ := family_geometry A x
  refine ⟨F,?_⟩
  intro p hp L hL hch hcomp halg hK hnorm hd
  obtain ⟨log,hl,_⟩ := main K p L hd A n D hg
  obtain ⟨u,hu,he⟩ := F.generic main p hd D hg log hl
  refine ⟨log,hl,?_⟩
  intro Y T M y
  obtain ⟨hI,hT,hr⟩ := family_conclusions Y T u hu he
  have hM : M.rank = F.d := tupleMono_rank F.B A F.P F.f F.π F.limit F.C F.good D hg
  exact ⟨hI,by rwa [hM] at hT,hr⟩

end
end Q484.Rank
