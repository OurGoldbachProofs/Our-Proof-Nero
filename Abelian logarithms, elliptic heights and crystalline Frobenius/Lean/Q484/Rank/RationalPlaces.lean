import Q484.Rank.FamilyGeometry
import Q484.Rank.RationalEmbeddings
import Q484.Rank.BasisStructural
import Q484.Rank.GeometricChartEntry

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
variable {J : Type} [Fintype J] {n : ℕ}

def rationalPart {I K : Type} [Field K] [CharZero K] (V : Submodule K (I → K)) :
    Submodule ℚ (I → ℚ) :=
  (V.restrictScalars ℚ).comap
    (LinearMap.pi fun i => (Algebra.linearMap ℚ K).comp (LinearMap.proj i))

def geometricTuple (A : AbelianVariety ℚ) (x : J → A.points) :
    J → (baseChangeAbelian (AlgebraicClosure ℚ) A).points :=
  fun j => (baseChangeModel (AlgebraicClosure ℚ) A.variety).extend
    (baseChange_respectsAdd (AlgebraicClosure ℚ) A.variety) (x j)

theorem rational_places (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : J → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧ ∀ (p : ℕ) [Fact p.Prime],
      let Y := basisLogMatrix A b p x
      let V := Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D))
      matrixHull ℚ (fun ij : Fin n × J => Y ij.1 ij.2) = rationalPart V ∧
      structuralRank ℚ Y = Y.rank ∧ Y.rank = matrixSpaceRank ℚ (rationalPart V) := by
  intro B
  obtain ⟨D,hD,hb,he⟩ := geometric_chart_entry (AlgebraicClosure ℚ) A b
  obtain ⟨F⟩ := family_geometry B (geometricTuple A x)
  refine ⟨F,D,hD,hb,?_⟩
  intro p hp Y V
  letI := complexPadicAlgebra p
  have h : ∀ e : AlgebraicClosure ℚ →+* ℂ_[p], ∃ u : Fin F.d → ℂ_[p],
      (letI := e.toAlgebra; AlgebraicIndependent (AlgebraicClosure ℚ) u) ∧
      ∀ i j, algebraMap ℚ_[p] ℂ_[p] (Y i j) =
        ∑ s, e (F.columns D s (i,j)) * u s := by
    intro e
    letI := e.toAlgebra
    obtain ⟨log,hl,_⟩ := main (AlgebraicClosure ℚ) p ℂ_[p] (complexPadic_dense p) B n D hD
    obtain ⟨u,hu,hg⟩ := F.generic main p (complexPadic_dense p) D hD log hl
    exact ⟨u,hu,fun i j => (he p ℂ_[p] log hl (x j) i).symm.trans (hg i j)⟩
  obtain ⟨hr,_,hv⟩ := rational_of_all_embeddings Y (F.columns D) h
  have hV : matrixHull ℚ (fun ij : Fin n × J => Y ij.1 ij.2) = rationalPart V :=
    Submodule.ext hv
  exact ⟨hV,hr,hr.symm.trans (congrArg (matrixSpaceRank ℚ) hV)⟩

end
end Q484.Rank

