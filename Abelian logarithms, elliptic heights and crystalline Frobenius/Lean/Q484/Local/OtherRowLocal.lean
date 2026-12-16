import Q484.AddChange.RowLocal
import Q484.Projection.HeightBlock
import Q484.Readout.ChartKeep

open CategoryTheory AlgebraicGeometry NumberField Q484.Main
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Readout
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

include hU in
theorem otherRowMem {F : Type} [Field F] [NumberField F] [Algebra K F]
    {n N : ℕ} [NeZero N] (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (y : FullGrid (Fin n) N) (h : chartKeep C Q label y) (j : Option (Fin n)) :
    (E.project _ (gridBlock Q label y j)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i := by
  have hx := h j
  rw [hU] at hx
  exact hx

include he hU in
theorem otherRowLocal [Fintype I] (R : E.points) :
    ∃ (M : ℕ) (d : ℝ), 0 < M ∧ 0 ≤ d ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] {n N : ℕ} [NeZero N]
      (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F),
      N • Q = restrictPoints E.total (fieldPointArrow K F) R →
      ∀ (y : FullGrid (Fin n) N) (h : chartKeep C Q label y) (j : Option (Fin n))
        (v : FinitePlace F) t,
        v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
          Real.exp (Real.log ((v (M:F))⁻¹) + d *
            (logSize (pivotRatios e i (E.project _ (gridBlock Q label y j))
              (otherRowMem E e i C hU Q label y h j)) v.1 +
            (Real.log ((v (M:F))⁻¹) + Real.log ((v (N:F))⁻¹)))) := by
  obtain ⟨M,d,_,hM,hd,_,hl⟩ := rowLocal E e he i C.U hU.ge C.coord R
  refine ⟨M,d,hM,hd,?_⟩
  intro F _ _ _ n N _ Q label hQ y h j v t
  obtain ⟨m,hm,hy⟩ := Q484.Projection.heightBlock Q _ label y hQ j
  exact (hl F (gridBlock Q label y j) N m (NeZero.pos N) hm hy
    (otherRowMem E e i C hU Q label y h j) (h j)).1 v t

end Q484.Local
