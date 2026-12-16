import Q484.Geometry.Abelian
import Q484.Geometry.Translations

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety
noncomputable section
universe u
variable {K : Type u} [Field K] (A : AbelianVariety K)

theorem noetherian_scheme : AlgebraicGeometry.IsNoetherian A.variety.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian A.variety.hom
  have hcompact := QuasiCompact.compactSpace_of_compactSpace A.variety.hom
  exact ⟨⟩

theorem noetherian_space : NoetherianSpace ↥A.variety.left := by
  have := A.noetherian_scheme
  infer_instance

attribute [local instance] schemePointZariski

theorem noetherian_points : NoetherianSpace A.points := by
  have := A.noetherian_space
  exact pointZariski_noetherian A.variety

/-- Evaluate multiplication on the universal point. -/
def multiplication (n : ℤ) : A.variety ⟶ A.variety :=
  (n • Additive.ofMul (𝟙 A.variety)).toMul

theorem multiplication_apply (n : ℤ) {T : Over (Spec (.of K))}
    (x : schemePoints A.variety T) :
    x.toMul ≫ A.multiplication n = (n • x).toMul := by
  change (restrictPoints A.variety x.toMul
    (n • Additive.ofMul (𝟙 A.variety))).toMul = _
  have hx : restrictPoints A.variety x.toMul (Additive.ofMul (𝟙 A.variety)) = x :=
    congrArg Additive.ofMul (Category.comp_id x.toMul)
  rw [map_zsmul, hx]

theorem continuous_zsmul (n : ℤ) : Continuous (fun x : A.points => n • x) := by
  have h : (fun x : A.points => n • x) =
      fun x => Additive.ofMul (x.toMul ≫ A.multiplication n) := by
    funext x
    exact congrArg Additive.ofMul (A.multiplication_apply n x).symm
  rw [h]
  exact pointZariski_continuous A.variety A.variety (A.multiplication n)

theorem continuous_nsmul (n : ℕ) : Continuous (fun x : A.points => n • x) := by
  simpa only [natCast_zsmul] using A.continuous_zsmul (n : ℤ)

end
end Q484.Geometry.AbelianVariety
