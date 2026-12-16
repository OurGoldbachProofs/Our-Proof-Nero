import Q484.Geometry.TorsorLocal
import Q484.Geometry.AmbientOperations
import Q484.Geometry.OpenProjection

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [TopologicalSpace L]
    {A : AbelianVariety K} (E : VectorExtension A)

attribute [local instance] fieldPointTopology AbelianVariety.ambientTopology VectorExtension.ambientTopology

/-- A scheme section near the identity gives a local continuous right inverse
on field points. No normalization of its value at zero is required. -/
theorem continuous_section_at_zero (U : A.variety.left.Opens)
    (he : pointSupport A.variety (0 : A.points).toMul ∈ U)
    (σ : openSource A.variety U ⟶ E.total)
    (hσ : σ ≫ E.projection = openArrow A.variety U) :
    ∃ s : A.pointsOver L → E.ambientPoints L, ContinuousAt s 0 ∧
      ∀ᶠ x in 𝓝 0, E.project (Over.mk (fieldSpecMap K L)) (s x) = x := by
  classical
  let W := {x : A.pointsOver L | x.toMul.left (⊥ : PrimeSpectrum L) ∈ U}
  have ho : IsOpen W := fieldPoint_domain_open (A := A.variety) (L := L) U
  have hz : (0 : A.pointsOver L) ∈ W := by
    rw [← map_zero (A.extend L)]
    change (0 : A.points).toMul.left (fieldSpecMap K L (⊥ : PrimeSpectrum L)) ∈ U
    rw [Subsingleton.elim (fieldSpecMap K L (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact he
  let t : W → E.ambientPoints L := fun x =>
    Additive.ofMul (liftOpenPoint U x.val.toMul x.property ≫ σ)
  have ht : Continuous t :=
    (fieldPoint_map_continuous L σ).comp (liftOpenPoint_continuous (A := A.variety) (L := L) U)
  let s : A.pointsOver L → E.ambientPoints L := fun x => if h : x ∈ W then t ⟨x,h⟩ else 0
  have hs (x : A.pointsOver L) (hx : x ∈ W) : s x = t ⟨x,hx⟩ := dite_eq_left hx
  have hcont : ContinuousOn s W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : W.domRestrict s = t := funext fun x => hs x.val x.property
    rw [heq]
    exact ht
  refine ⟨s, hcont.continuousAt (ho.mem_nhds hz), ?_⟩
  filter_upwards [ho.mem_nhds hz] with x hx
  rw [hs x hx]
  apply Additive.toMul.injective
  change (liftOpenPoint U x.toMul hx ≫ σ) ≫ E.projection = x.toMul
  rw [Category.assoc, hσ, liftOpenPoint_fac]

theorem isOpenMap_project_of_section [IsTopologicalAddGroup (E.ambientPoints L)]
    [IsTopologicalAddGroup (A.pointsOver L)] (U : A.variety.left.Opens)
    (he : pointSupport A.variety (0 : A.points).toMul ∈ U)
    (σ : openSource A.variety U ⟶ E.total)
    (hσ : σ ≫ E.projection = openArrow A.variety U) :
    IsOpenMap (E.project (Over.mk (fieldSpecMap K L)) : E.ambientPoints L → A.pointsOver L) := by
  obtain ⟨s, hs, hπ⟩ := E.continuous_section_at_zero (L := L) U he σ hσ
  exact isOpenMap_of_torsor_section (E.project (Over.mk (fieldSpecMap K L))) s hs hπ

end
end Q484.Geometry.VectorExtension
