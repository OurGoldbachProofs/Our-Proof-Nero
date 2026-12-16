import Q484.Geometry.Adapted

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {I ρ : Type} [Finite I] [Fintype ρ] (D : A.parameters ρ)
    (f : I → (B.variety.left ⟶ A.variety.left))
    (he : ∀ i, f i (pointSupport B.variety B.origin) ∈ D.U)
    {g : ℕ} (sel : I × ρ ≃ Fin g)

def productRegularOpen : B.variety.left.Opens :=
  ⟨⋂ i, ((f i ⁻¹ᵁ D.U) : Set B.variety.left),
    isOpen_iInter_of_finite (fun i => (f i ⁻¹ᵁ D.U).isOpen)⟩

theorem productRegularOpen_le (i : I) :
    productRegularOpen A B D f ≤ f i ⁻¹ᵁ D.U :=
  fun _ hx => Set.mem_iInter.mp hx i

def productRegularChart : B.parameters (Fin g) where
  U := productRegularOpen A B D f
  he := Set.mem_iInter.mpr he
  coord k := (f (sel.symm k).1).appLE D.U (productRegularOpen A B D f)
    (productRegularOpen_le A B D f (sel.symm k).1) (D.coord (sel.symm k).2)

theorem productRegularChart_mem (x : B.points) :
    pointSupport B.variety x.toMul ∈ (productRegularChart A B D f he sel).U ↔
      ∀ i, f i (pointSupport B.variety x.toMul) ∈ D.U :=
  Set.mem_iInter

theorem productRegularChart_evalK (x : B.points)
    (hx : ∀ i, f i (pointSupport B.variety x.toMul) ∈ D.U) (i : I) (j : ρ) :
    (productRegularChart A B D f he sel).evalK x.toMul
      ((productRegularChart_mem A B D f he sel x).mpr hx) (sel (i,j)) =
    sectionValue D.U (D.coord j) (x.toMul.left ≫ f i) (hx i) := by
  unfold RegularChart.evalK productRegularChart
  simp only [Equiv.symm_apply_apply]
  exact sectionValue_pullLE (f i) D.U (productRegularOpen A B D f)
    (productRegularOpen_le A B D f i) (D.coord j) x.toMul.left
    ((productRegularChart_mem A B D f he sel x).mpr hx)

end
end Q484.Rank
