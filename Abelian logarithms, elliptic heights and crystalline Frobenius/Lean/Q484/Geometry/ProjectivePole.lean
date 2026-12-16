import Q484.Projection.RatioOpen
import Q484.Projection.ChartPullback
import Q484.Geometry.SpecBasic

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Geometry
open Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem fromSpec_basic {Y : Scheme.{0}} {V : Y.Opens} (hV : IsAffineOpen V)
    (a : Γ(Y,V)) :
    (Spec Γ(Y,V)).basicOpen ((Scheme.ΓSpecIso _).inv a) =
      hV.fromSpec ⁻¹ᵁ Y.basicOpen a := by
  rw [specBasic]
  have he : hV.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen a = V.ι ⁻¹ᵁ Y.basicOpen a :=
    Scheme.Opens.toSpecΓ_preimage_basicOpen V a
  change _ = (hV.isoSpec.inv ≫ V.ι) ⁻¹ᵁ _
  rw [Scheme.Hom.comp_preimage, ← he, ← Scheme.Hom.comp_preimage, hV.isoSpec.inv_hom_id]
  rfl

variable {ι K : Type} [Field K] (Y : Over (Spec (.of K)))
    (e : Y.left ⟶ space ι K) [IsClosedImmersion e] (i : ι)

theorem projective_ratio_open
    [Algebra K Γ(Y.left, e ⁻¹ᵁ U K i)]
    (q : poly K i →ₐ[K] Γ(Y.left, e ⁻¹ᵁ U K i))
    (hq : ∀ p, q p = e.app (U K i) (chartEquiv K i p))
    (j : {j : ι // j ≠ i}) :
    (Spec Γ(Y.left, e ⁻¹ᵁ U K i)).basicOpen ((Scheme.ΓSpecIso _).inv (q (X j))) ≤
      ((affine_U K i).preimage e).fromSpec ⁻¹ᵁ (e ⁻¹ᵁ U K j.val) := by
  rw [fromSpec_basic ((affine_U K i).preimage e), hq, chartEquiv_X,
    ← Scheme.preimage_basicOpen, ratio_basicOpen]
  intro x hx
  exact hx.2

end Q484.Geometry
