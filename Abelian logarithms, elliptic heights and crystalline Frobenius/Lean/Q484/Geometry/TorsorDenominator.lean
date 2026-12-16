import Q484.Geometry.PolePoint
import Q484.Geometry.TorsorPole
import Q484.Geometry.VectorDenominator
import Q484.Projection.TorsorSection

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section
variable {K : Type} [Field K] {A : AbelianVariety K}
    {T : Over (Spec (.of K))} (h : Γ(T.left, ⊤))

namespace VectorExtension

attribute [local instance] fieldPointTopology

theorem affine_torsor_pole (E : VectorExtension A) [IsAffine T.left]
    (f : T ⟶ A.variety) (s : poleOpen (T := T) h ⟶ E.total)
    (hs : s ≫ E.projection = poleInclusion (T := T) h ≫ f)
    (L : Type) [NontriviallyNormedField L] [Algebra K L] :
    ∃ b : T ⟶ E.total, b ≫ E.projection = f ∧ ∃ n : ℕ, ∀ d ≥ n,
      ∃ q : (Over.mk (fieldSpecMap K L) ⟶ T) → Fin E.degree → L, Continuous q ∧
        ∀ x : Over.mk (fieldSpecMap K L) ⟶ poleOpen (T := T) h,
          sectionScalar T L h (x ≫ poleInclusion (T := T) h) ≠ 0 →
          (Additive.ofMul (x ≫ s) : E.ambientPoints L) =
            Additive.ofMul ((x ≫ poleInclusion (T := T) h) ≫ b) +
              E.ambientKernel L ((sectionScalar T L h (x ≫ poleInclusion (T := T) h) ^ d)⁻¹ •
                q (x ≫ poleInclusion (T := T) h)) := by
  obtain ⟨b,hb⟩ := Q484.Projection.affineLift E f
  have he : s ≫ E.projection = (poleInclusion (T := T) h ≫ b) ≫ E.projection := by
    rw [Category.assoc, hb, hs]
  obtain ⟨n,hn⟩ := vectorDenominator h (E.torsorDifference s (poleInclusion (T := T) h ≫ b) he)
  refine ⟨b,hb,n,fun d hd => ?_⟩
  obtain ⟨a,ha⟩ := hn d hd
  refine ⟨fun y i => sectionScalar T L (a i) y,
    continuous_pi fun i => sectionScalar_continuous T L (a i), ?_⟩
  exact E.torsorPole_eval (poleInclusion (T := T) h) s b he L h d a ha

end VectorExtension
end
end Q484.Geometry

