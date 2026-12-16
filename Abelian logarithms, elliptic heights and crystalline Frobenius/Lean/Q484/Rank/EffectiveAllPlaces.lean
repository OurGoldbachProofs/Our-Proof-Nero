import Q484.Rank.EffectiveSpace
import Q484.Rank.RationalPlaces
namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
variable {J : Type} [Fintype J] {n : ℕ}

/-- Ganz Theorem 3.1 supplies a spanning family of the rational tangent
matrix space from equations. The finite-grid evaluation below is uniform
in this family and needs no prime or logarithm as input. -/
theorem effective_all_places (main : allPlacesAbelianLogarithm)
    {m s : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) (M : Fin s → Matrix (Fin n) (Fin m) ℚ)
    (F : FamilyGeometry (baseChangeAbelian (AlgebraicClosure ℚ) A) (geometricTuple A x))
    (D : (baseChangeAbelian (AlgebraicClosure ℚ) A).parameters (Fin n))
    (hD : (baseChangeAbelian (AlgebraicClosure ℚ) A).goodParameters D)
    (hb : rationalBasisChart (AlgebraicClosure ℚ) A b D)
    (hspan : Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) =
      rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))) :
    ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
      structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank M ∧
      (basisLogMatrix A b p x).rank = effectiveSpaceRank M := by
  let B := baseChangeAbelian (AlgebraicClosure ℚ) A
  have he :
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [Algebra (AlgebraicClosure ℚ) L]
        (log : (baseChangeAbelian (AlgebraicClosure ℚ) A).points →+ (Fin n → L)),
        (baseChangeAbelian (AlgebraicClosure ℚ) A).normalizedLog p D log →
        ∀ (x : A.points) (i : Fin n),
          log ((baseChangeModel (AlgebraicClosure ℚ) A.variety).extend (baseChange_respectsAdd (AlgebraicClosure ℚ) A.variety) x) i =
          algebraMap ℚ_[p] L (A.basisLog b p ℚ_[p] x i) := by
    let N : Model A.variety B.variety := baseChangeModel (AlgebraicClosure ℚ) A.variety
    have h : N.respectsAdd := baseChange_respectsAdd (AlgebraicClosure ℚ) A.variety
    obtain ⟨C,hc,ec,he,rfl⟩ := hb
    intro p hp L hL hchar hnorm hcomp halg log hn x i
    have hres : A.normalizedLog p C (log.comp (N.extend h)) :=
      normalizedLog_pull C N.proj he (N.extend h) (N.extend_proj h) hn
    rw [A.basisLog_algebraMap b p L x i,
        A.normalizedLog_unique p C _ _ (A.basisLog_normalized b p L C hc ec) hres]
    rfl
  intro p hp
  let Y := basisLogMatrix A b p x
  let V := Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D))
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
  have hV : matrixHull ℚ (fun ij : Fin n × Fin m => Y ij.1 ij.2) = rationalPart V :=
    Submodule.ext hv
  rw [effectiveSpaceRank_eq, hspan, ← hV]
  exact ⟨basis_dimension A b p,rfl,hr.symm⟩

end
end Q484.Rank
