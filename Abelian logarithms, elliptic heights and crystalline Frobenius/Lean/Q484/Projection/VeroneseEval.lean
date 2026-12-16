import Q484.Projection.VeroneseCoordinates
import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.Projection.Veronese
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ι F L : Type} [Field F] [NormedField L] {X : Scheme.{0}}
    (e : X ⟶ space ι F) (y : Spec (.of L) ⟶ X)

theorem chart_top (i : ι) (hi : inChart (y ≫ e) i) : (y ≫ e) ⁻¹ᵁ U F i = ⊤ := by
  apply top_unique
  intro z _
  rw [show z = (⊥ : PrimeSpectrum L) from Subsingleton.elim _ _]
  exact hi

theorem sectionValue_pull (i : ι) (hi : inChart (y ≫ e) i) (s : Γ(space ι F, U F i)) :
    sectionValue (e ⁻¹ᵁ U F i) (e.app (U F i) s) y hi =
      (Scheme.ΓSpecIso (.of L)).hom (pull (y ≫ e) i (chart_top e y i hi) s) := by
  have h : ⊤ ≤ y ⁻¹ᵁ (e ⁻¹ᵁ U F i) := (chart_top e y i hi).ge
  have he := Scheme.Hom.appLE_comp_appLE y e (U F i) (e ⁻¹ᵁ U F i) ⊤ le_rfl h
  rw [Scheme.Hom.appLE_eq_app] at he
  exact congrArg (fun f : Γ(space ι F, U F i) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (f s)) he

theorem affineCoord_coord (z : Spec (.of L) ⟶ space ι F) (i : ι) (hi : inChart z i)
    (ht : z ⁻¹ᵁ U F i = ⊤) (j : ι) :
    affineCoord z i hi j = (Scheme.ΓSpecIso (.of L)).hom (coord z i ht j) := rfl

end Q484.Projection.Veronese
