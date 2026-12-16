import Q484.ReceivingFull.PointScale
import Q484.Projection.HeightGrid
import Q484.PositiveSection.ZeroGridRow

open CategoryTheory AlgebraicGeometry NumberField Q484.Geometry Q484.Local Q484.Readout
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
open scoped CategoryTheory.MonObj
namespace Q484.NodeVary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Filter Q484.Scales Q484.ReceivingFull
theorem gridPointScale {K I ρ : Type} [Field K] [NumberField K] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) = C.U)
    (R : E.points) (hsil : SilvermanHeight (K := K) A) (n : ℕ)
    {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ) {z : ℝ} (hz : 65 ≤ z) :
    ∀ᶠ r in atTop,
      let N := m r ^ k
      ∀ [NeZero N] (L : Type) [Field L] [NumberField L] [Algebra K L]
        (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
        N • Q = restrictPoints E.total (fieldPointArrow K L) R →
        ∀ (x : FullGrid (Fin n) N) (hx : chartKeep C Q label x),
        jointEnvelope (K := L) (fun v => ∃ j u, sectionValue C.U (C.coord u)
          (gridBlock Q label x j).toMul.left (hx j) = v) (smoothR (m r)^z) := by
  obtain ⟨H,_,h⟩ := grid_height E e he i C hU R hsil n
  filter_upwards [point_scale scale k H hz] with r hr
  intro N _ L _ _ _ Q label hQ x hx
  obtain ⟨f,a,hf,ha,hfin,harch,cost⟩ := h L N Q label hQ x hx
  refine ⟨f,a,hf,ha,?_,?_,fun s => (cost s).trans hr⟩
  · rintro v _ ⟨j,u,rfl⟩
    exact hfin v j u
  · rintro w _ ⟨j,u,rfl⟩
    exact harch w j u

#print axioms gridPointScale
end Q484.NodeVary
