import Q484.Geometry.ProjectiveChartMap
import Q484.Geometry.AmbientKernel

open CategoryTheory AlgebraicGeometry
open scoped Classical
namespace Q484.Geometry.VectorExtension
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {V : A.variety.left.Opens} (hV : IsAffineOpen V) [Algebra K Γ(A.variety.left, V)]
    (hbase : hV.isoSpec.inv ≫ V.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, V))))
    (s : V.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = V.ι)

def chartLift : specFamilySource K Γ(A.variety.left, V) ⟶ E.total :=
  Over.homMk (hV.isoSpec.inv ≫ s) (by
    change (hV.isoSpec.inv ≫ s) ≫ E.total.hom = _
    rw [← Over.w E.projection, Category.assoc, ← Category.assoc s, hs]
    exact hbase)

def chartLiftPoint {L : Type} [NontriviallyNormedField L] [Algebra K L]
    (φ : Γ(A.variety.left, V) →ₐ[K] L) : E.ambientPoints L :=
  Additive.ofMul (specFamily φ ≫ E.chartLift hV hbase s hs)

theorem chartLiftPoint_left {L : Type} [NontriviallyNormedField L] [Algebra K L]
    (φ : Γ(A.variety.left, V) →ₐ[K] L) :
    (E.chartLiftPoint hV hbase s hs φ).toMul.left = (specFamily φ).left ≫ hV.isoSpec.inv ≫ s := rfl

end
end Q484.Geometry.VectorExtension

