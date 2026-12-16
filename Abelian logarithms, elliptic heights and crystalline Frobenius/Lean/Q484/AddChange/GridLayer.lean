import Q484.AddChange.SectionLayer
import Q484.Projection.HeightGrid

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.AddChange
open Q484.Geometry Q484.Readout Q484.Local Q484.Mixed Q484.Spread Q484.TangentBase
open Q484.Projection.ProjectiveChart
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

theorem gridLayer {K I ρ : Type} [Field K] [NumberField K] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) = C.U)
    (R : E.points) (hsil : SilvermanHeight (K := K) A) {n : ℕ} :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (F : Fin n → ρ → MvPolynomial ρ K)
      (_ : ∀ j u, MvPolynomial.aeval C.coord (F j u) = D j (C.coord u)),
    ∃ (a b m : ℕ) (M H : ℝ), 0 < b ∧ 1 ≤ M ∧ 0 ≤ H ∧
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (N : ℕ) [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
      N • Q = restrictPoints E.total (fieldPointArrow K L) R →
      ∀ (x : FullGrid (Fin n) N) (hx : chartKeep C Q label x) (J : ℕ),
        jointEnvelope (K := L)
          (fun z => ∃ v : Option (Fin n) × ρ, ∃ j h : ℕ, j ≤ N ∧ h ≤ J ∧ ∃ t,
            (layerPolynomial (sectionJet C (fun l => D l) (gridBlock Q label x v.1)
              (hx v.1) (C.coord v.2)) ((j : L) / N) h).coeff t = z)
          (sectionCost a b m J M (H * (1 + Real.log N)) + J * Real.log N) := by
  letI := (sectionConstants C).toAlgebra
  intro D F hF
  obtain ⟨H,hH,hgrid⟩ := Q484.Projection.grid_height E e he i C hU R hsil n
  obtain ⟨a,b,m,M,hb,hM,h⟩ := sectionLayer (E := E) C D F hF
  refine ⟨a,b,m,M,H,hb,hM,hH,?_⟩
  intro L _ _ _ N _ Q label hQ x hx J
  obtain ⟨f,w,hf,hw,hf',hw',hc⟩ := hgrid L N Q label hQ x hx
  refine h (gridBlock Q label x) hx ?_ J N (NeZero.pos N)
  refine ⟨f,w,hf,hw,?_,?_,hc⟩
  · rintro v _ ⟨j,u,rfl⟩
    exact hf' v j u
  · rintro v _ ⟨j,u,rfl⟩
    exact hw' v j u

end Q484.AddChange
