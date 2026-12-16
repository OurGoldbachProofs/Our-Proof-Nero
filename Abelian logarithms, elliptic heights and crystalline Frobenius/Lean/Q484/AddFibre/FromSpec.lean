import Q484.Projection.ProjectiveChartRing

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart

namespace Q484.AddFibre

lemma fromSpec_appLE_self {X : Scheme} {V : X.Opens} (hV : IsAffineOpen V)
    (h : ⊤ ≤ hV.fromSpec ⁻¹ᵁ V) :
    hV.fromSpec.appLE V ⊤ h = (Scheme.ΓSpecIso Γ(X, V)).inv := by
  rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have he : (eqToHom hV.fromSpec_preimage_self).op ≫ (homOfLE h).op = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id, Category.comp_id]

variable {ι K : Type} [Field K] {X : Scheme.{0}} (e : X ⟶ space ι K) (i : ι)
    (hU : IsAffineOpen (e ⁻¹ᵁ U K i))

theorem fromSpec_top : ⊤ ≤ (hU.fromSpec ≫ e) ⁻¹ᵁ U K i :=
  hU.fromSpec_preimage_self.ge

theorem fromSpec_ratio (k : ι) :
    (hU.fromSpec ≫ e).appLE (U K i) ⊤ (fromSpec_top e i hU)
      (sectionEquiv K i (ratio K i k)) =
    (Scheme.ΓSpecIso Γ(X, e ⁻¹ᵁ U K i)).inv
      (e.app (U K i) (sectionEquiv K i (ratio K i k))) := by
  rw [Scheme.Hom.comp_appLE]
  erw [fromSpec_appLE_self hU hU.fromSpec_preimage_self.ge]
  rfl

end Q484.AddFibre
