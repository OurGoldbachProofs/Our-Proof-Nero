import Q484.Projection.VeroneseCoordinates
import Q484.Projection.ProjectiveChartConstants

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection.Veronese
open ProjectiveChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {ι κ : Type} (F : Type) [Field F] (i : ι) (j : κ)
    (r : poly F j →ₐ[F] poly F i)

def chartRingMap : Γ(space κ F, U F j) ⟶ Γ(space ι F, U F i) :=
  CommRingCat.ofHom ((chartEquiv F i).toRingHom.comp
    (r.toRingHom.comp (chartEquiv F j).symm.toRingHom))

theorem chartRingMap_surjective (hr : Function.Surjective r) :
    Function.Surjective (chartRingMap F i j r) :=
  (chartEquiv F i).surjective.comp (hr.comp (chartEquiv F j).symm.surjective)

theorem chartRingMap_apply (x : poly F j) :
    chartRingMap F i j r (chartEquiv F j x) = chartEquiv F i (r x) := by
  change chartEquiv F i (r ((chartEquiv F j).symm (chartEquiv F j x))) = _
  rw [RingEquiv.symm_apply_apply]

def fromChartAux : (U F i).toScheme ⟶ (U F j).toScheme :=
  (affine_U F i).isoSpec.hom ≫ Spec.map (chartRingMap F i j r) ≫ (affine_U F j).isoSpec.inv

theorem fromChartAux_isoSpec :
    fromChartAux F i j r ≫ (affine_U F j).isoSpec.hom =
      (affine_U F i).isoSpec.hom ≫ Spec.map (chartRingMap F i j r) := by
  simp only [fromChartAux, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def fromChart : (U F i).toScheme ⟶ space κ F :=
  fromChartAux F i j r ≫ (U F j).ι

theorem fromChart_projection :
    fromChart F i j r ≫ projection κ F = (U F i).ι ≫ projection ι F := by
  have hc : CommRingCat.ofHom ((chartEquiv F j).toRingHom.comp C) ≫ chartRingMap F i j r =
      CommRingCat.ofHom ((chartEquiv F i).toRingHom.comp C) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    have h : r (C a) = C a := r.commutes a
    exact (chartRingMap_apply F i j r (C a)).trans (congrArg (chartEquiv F i) h)
  apply (cancel_epi (affine_U F i).isoSpec.inv).mp
  simp only [fromChart, fromChartAux, Category.assoc, Iso.inv_hom_id_assoc,
    chart_projection, ← Spec.map_comp, hc]

theorem fromChart_mem (x : (U F i).toScheme) : fromChart F i j r x ∈ U F j :=
  (fromChartAux F i j r x).property

variable {T : Scheme} (t : T ⟶ (U F i).toScheme)

theorem incl_preimage : (t ≫ (U F i).ι) ⁻¹ᵁ U F i = ⊤ := by
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]

theorem fromChart_preimage : (t ≫ fromChart F i j r) ⁻¹ᵁ U F j = ⊤ := by
  rw [fromChart, ← Category.assoc]
  exact incl_preimage F j _

private theorem fromChart_app :
    (fromChart F i j r).appLE (U F j) ⊤ (by
      rw [fromChart, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
        Scheme.Hom.preimage_top]) =
      chartRingMap F i j r ≫ (U F i).ι.appLE (U F i) ⊤ (U F i).ι_preimage_self.ge := by
  have : IsAffine (U F i).toScheme := affine_U F i
  apply Spec.map_injective
  apply (cancel_mono (affine_U F j).fromSpec).mp
  rw [IsAffineOpen.SpecMap_appLE_fromSpec _ _ (isAffineOpen_top _), Spec.map_comp,
    Category.assoc]
  have h : Spec.map (chartRingMap F i j r) ≫ (affine_U F j).fromSpec =
      (affine_U F i).isoSpec.inv ≫ fromChart F i j r := by
    simp only [fromChart, fromChartAux, IsAffineOpen.fromSpec, Category.assoc,
      Iso.inv_hom_id_assoc]
  rw [h, ← Category.assoc]
  have hi := IsAffineOpen.SpecMap_appLE_fromSpec (U F i).ι (affine_U F i)
    (isAffineOpen_top _) (U F i).ι_preimage_self.ge
  exact congrArg (fun z => z ≫ fromChart F i j r)
    ((cancel_mono (U F i).ι).mp (by rw [Category.assoc]; exact hi.symm))

theorem pull_fromChart (x : poly F j) :
    pull (t ≫ fromChart F i j r) j (fromChart_preimage F i j r t) (chartEquiv F j x) =
      pull (t ≫ (U F i).ι) i (incl_preimage F i t) (chartEquiv F i (r x)) := by
  have h : (t ≫ fromChart F i j r).appLE (U F j) ⊤ (fromChart_preimage F i j r t).ge =
      chartRingMap F i j r ≫ (t ≫ (U F i).ι).appLE (U F i) ⊤ (incl_preimage F i t).ge := by
    have h' := congrArg (fun z => z ≫ t.appLE ⊤ ⊤ le_rfl) (fromChart_app F i j r)
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE] at h'
    exact h'
  exact (ConcreteCategory.congr_hom h (chartEquiv F j x)).trans
    (congrArg ((t ≫ (U F i).ι).appLE (U F i) ⊤ (incl_preimage F i t).ge)
      (chartRingMap_apply F i j r x))

end
end Q484.Projection.Veronese
