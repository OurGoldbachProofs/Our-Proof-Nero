import Q484.Projection.VeroneseChart

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Projection.Veronese

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι κ : Type} (F : Type) [Field F] (i : ι) (j : κ)
    (r : poly F j →ₐ[F] poly F i) (hr : Function.Surjective r)
    (f : space ι F ⟶ space κ F)
    (hu : f ⁻¹ᵁ U F j = U F i) (hf : (U F i).ι ≫ f = fromChart F i j r)

include hr in
theorem closed_fromChartAux : IsClosedImmersion (fromChartAux F i j r) := by
  have : IsClosedImmersion (Spec.map (chartRingMap F i j r)) :=
    IsClosedImmersion.spec_of_surjective _ (chartRingMap_surjective F i j r hr)
  unfold fromChartAux
  infer_instance

include hu hf in
theorem restrict_eq_fromChartAux :
    f ∣_ U F j = ((space ι F).isoOfEq hu).hom ≫ fromChartAux F i j r := by
  rw [← cancel_mono (U F j).ι, morphismRestrict_ι, Category.assoc]
  change _ = ((space ι F).isoOfEq hu).hom ≫ fromChart F i j r
  rw [← hf, ← Category.assoc, Scheme.isoOfEq_hom_ι]

include hr hu hf in
theorem closed_restrict : IsClosedImmersion (f ∣_ U F j) := by
  have := closed_fromChartAux F i j r hr
  rw [restrict_eq_fromChartAux F i j r f hu hf]
  infer_instance

include hr hu hf in
theorem closed_restrict_comp {X : Scheme.{0}} (e : X ⟶ space ι F) [IsClosedImmersion e] :
    IsClosedImmersion ((e ≫ f) ∣_ U F j) := by
  have := closed_restrict F i j r hr f hu hf
  rw [morphismRestrict_comp]
  infer_instance

end Q484.Projection.Veronese
