import Q484.Projection.HeightGrid
import Q484.PositiveSection.ZeroGridRow

open CategoryTheory AlgebraicGeometry NumberField Q484.Geometry Q484.Local Q484.Readout
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
open scoped CategoryTheory.MonObj
namespace Q484.PositiveSection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem zeroGridPoint {K I ρ : Type} [Field K] [NumberField K] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) = C.U)
    (hsil : SilvermanHeight (K := K) A) (n : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (N : ℕ) [NeZero N]
        (label : (Fin n → ZMod N) →+ fieldRows E.total L)
        (x : FullGrid (Fin n) N) (hx : chartKeep C 0 label x),
        jointEnvelope (K := L) (fun z => ∃ j u, sectionValue C.U (C.coord u)
          (gridBlock 0 label x j).toMul.left (hx j) = z) (H * (1 + Real.log N)) := by
  obtain ⟨H,hH,h⟩ := grid_height E e he i C hU 0 hsil n
  refine ⟨H,hH,?_⟩
  intro L _ _ _ N _ label x hx
  obtain ⟨f,a,hf,ha,hfin,harch,cost⟩ := h L N 0 label
    (by rw [smul_zero, map_zero]) x hx
  refine ⟨f,a,hf,ha,?_,?_,cost⟩
  · rintro v _ ⟨j,u,rfl⟩
    exact hfin v j u
  · rintro w _ ⟨j,u,rfl⟩
    exact harch w j u

#print axioms zeroGridPoint
end Q484.PositiveSection
