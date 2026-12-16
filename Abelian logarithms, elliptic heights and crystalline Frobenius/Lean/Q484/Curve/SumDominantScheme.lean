import Q484.Geometry.AbelianTopology
import Q484.Geometry.OrbitDense

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (A : AbelianVariety k)
    {X P : Over (Spec (.of k))} {g : ℕ}
    (p : Fin g → (P ⟶ X)) (f : X ⟶ A.variety)

def sumPowerMap : P ⟶ A.variety :=
  (∑ i, (Additive.ofMul (p i ≫ f) : schemePoints A.variety P)).toMul

theorem sumPowerMap_apply (v : fieldSource k ⟶ P) :
    (Additive.ofMul (v ≫ sumPowerMap A p f) : A.points) =
      ∑ i, (Additive.ofMul ((v ≫ p i) ≫ f) : A.points) := by
  change restrictPoints A.variety v
    (∑ i, (Additive.ofMul (p i ≫ f) : schemePoints A.variety P)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg Additive.ofMul (Category.assoc v (p i) f).symm

theorem sumPowerMap_dominant
    (hp : IsLimit (Fan.mk (f := fun _ : Fin g => X) P p))
    (hd : Dense (Set.range (fun v : Fin g → (fieldSource k ⟶ X) =>
      ∑ i, (Additive.ofMul (v i ≫ f) : A.points)))) :
    IsDominant (sumPowerMap A p f).left := by
  let s := fun y : A.points => pointSupport A.variety y.toMul
  have hs : Topology.IsInducing s := ⟨rfl⟩
  let C := closure (Set.range (sumPowerMap A p f).left)
  have hc : IsClosed C := isClosed_closure
  have sub : Set.range (fun v : Fin g → (fieldSource k ⟶ X) =>
      ∑ i, (Additive.ofMul (v i ≫ f) : A.points)) ⊆ s ⁻¹' C := by
    rintro _ ⟨v,rfl⟩
    let w : fieldSource k ⟶ P := Fan.IsLimit.lift hp v
    have he : (Additive.ofMul (w ≫ sumPowerMap A p f) : A.points) =
        ∑ i, (Additive.ofMul (v i ≫ f) : A.points) := by
      rw [sumPowerMap_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show w ≫ p i = v i from Fan.IsLimit.fac hp v i]
    change (∑ i, (Additive.ofMul (v i ≫ f) : A.points)) ∈ s ⁻¹' C
    rw [← he]
    exact subset_closure (show s (Additive.ofMul (w ≫ sumPowerMap A p f)) ∈
      Set.range (sumPowerMap A p f).left from ⟨pointSupport P w,rfl⟩)
  have inc : Set.range (pointSupport A.variety) ⊆ C := by
    rintro _ ⟨y,rfl⟩
    exact closure_minimal sub (hc.preimage hs.continuous) (hd (Additive.ofMul y))
  refine ⟨?_⟩
  intro x
  exact closure_minimal inc hc (denseRange_pointSupport A.variety x)

end
end Q484.Curve
