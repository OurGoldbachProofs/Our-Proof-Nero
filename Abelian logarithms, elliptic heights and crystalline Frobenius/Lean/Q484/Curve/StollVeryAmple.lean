import Q484.Curve.GGKUniform
import Q484.Geometry.AffineEval

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

/-- Geometric degree in projective coordinates: use all linear sections
having finite intersection. In characteristic zero the usual equivalence
with degree uses Bézout and a transverse general linear section. -/
def stollLinearDegree {k Y I : Type} [Field k] (v : Y → I → k) (Z : Set Y) : ℕ :=
  sSup {n | ∃ U : Submodule k (I → k), (Z ∩ v ⁻¹' (U : Set (I → k))).Finite ∧
    (Z ∩ v ⁻¹' (U : Set (I → k))).ncard = n}

/-- Affine-chart description of a projective embedding. On the i-th
standard open the coordinate ratios generate the affine coordinate ring. -/
def stollProjectiveEmbedding {k : Type} [Field k] (B : AbelianVariety k)
    {I : Type} (v : B.points → I → k) : Prop :=
  (∀ y, v y ≠ 0) ∧
  (∀ y z, ∀ a : k, v z = a • v y → y = z) ∧
  ∃ U : I → B.variety.left.Opens, (⨆ i, U i) = ⊤ ∧
    ∀ i, IsAffineOpen (U i) ∧
      (∀ y : B.points, pointSupport B.variety y.toMul ∈ U i ↔ v y i ≠ 0) ∧
      ∃ r : I → Γ(B.variety.left, U i),
        (letI := sectionAlgebra (A := B.variety) (U i)
         Algebra.adjoin k (Set.range r) = ⊤) ∧
        ∀ (y : B.points) (hy : pointSupport B.variety y.toMul ∈ U i) j,
          sectionValue (U i) (r j) y.toMul.left hy = v y j / v y i

def stollVeryAmple (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (B : AbelianVariety k) (deg : Set B.points → ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : B.points → I → k),
    stollProjectiveEmbedding B v ∧ deg = stollLinearDegree v

theorem stollVeryAmple_of_embedding {k I : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Fintype I] (B : AbelianVariety k) (v : B.points → I → k)
    (emb : stollProjectiveEmbedding B v) :
    stollVeryAmple k B (stollLinearDegree v) :=
  ⟨I,inferInstance,v,emb,rfl⟩

end
end Q484.Curve
