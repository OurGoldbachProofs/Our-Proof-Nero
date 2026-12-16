import Q484.Geometry.Abelian

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Local
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] (A : AbelianVariety K)

def relativePointEquiv (L : Type) [Field L] [Algebra K L] :
    A.pointsOver L ≃ (Over.mk (fieldSpecMap K L) ⟶ A.variety) :=
  Additive.toMul

theorem relativeTorsion (x : A.pointsOver L) (N : ℕ) :
    N • x = 0 ↔ x.toMul ^ N = 1 :=
  Iff.rfl

def relativePointFinset (T : Finset (Over.mk (fieldSpecMap K L) ⟶ A.variety)) :
    Finset (A.pointsOver L) :=
  T.map (relativePointEquiv A L).symm.toEmbedding

@[simp] theorem relativePointFinset_card (T : Finset (Over.mk (fieldSpecMap K L) ⟶ A.variety)) :
    (relativePointFinset A T).card = T.card :=
  Finset.card_map (relativePointEquiv A L).symm.toEmbedding

@[simp] theorem relativePointFinset_mem (T : Finset (Over.mk (fieldSpecMap K L) ⟶ A.variety))
    (x : A.pointsOver L) :
    x ∈ relativePointFinset A T ↔ x.toMul ∈ T := by
  rw [relativePointFinset, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun hx => ⟨x.toMul, hx, rfl⟩

theorem relativeBadTorsion (U : A.variety.left.Opens) (N : ℕ)
    (T : Finset (Over.mk (fieldSpecMap K L) ⟶ A.variety))
    (ht : ∀ x : Over.mk (fieldSpecMap K L) ⟶ A.variety,
      x ^ N = 1 → x.left (⊥ : PrimeSpectrum L) ∉ U → x ∈ T) :
    ∃ B : Finset (A.pointsOver L), B.card = T.card ∧
      ∀ x : A.pointsOver L, N • x = 0 → x.toMul.left (⊥ : PrimeSpectrum L) ∉ U → x ∈ B := by
  refine ⟨relativePointFinset A T, relativePointFinset_card A T, fun x hx hu => ?_⟩
  exact (relativePointFinset_mem A T x).mpr (ht x.toMul ((relativeTorsion A x N).mp hx) hu)

end
end Q484.Local
