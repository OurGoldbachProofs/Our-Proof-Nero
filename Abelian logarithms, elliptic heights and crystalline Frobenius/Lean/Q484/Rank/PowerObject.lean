import Q484.Geometry.Abelian

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

private theorem powerObject_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] (A : C) [GrpObj A] [IsCommMonObj A]
    (I : Type) [HasLimitsOfShape (Discrete I) C] :
    ∃ (X : C) (_ : GrpObj X) (_ : IsCommMonObj X) (π : I → (X ⟶ A)),
      (∀ i, IsMonHom (π i)) ∧ Nonempty (IsLimit (Fan.mk (f := fun _ : I => A) X π)) := by
  let F : I → Grp C := fun _ => Grp.mk A
  let P := ∏ᶜ F
  let π : I → (P.X ⟶ A) := fun i => (Limits.Pi.π F i).hom.hom
  have hp : ∀ i, IsMonHom (π i) := by
    intro i
    unfold π
    infer_instance
  have h : IsLimit (Fan.mk (f := fun _ : I => A) P.X π) :=
    isLimitOfHasProductOfPreservesLimit (Grp.forget C) F
  have hc : IsCommMonObj P.X := by
    apply (isCommMonObj_iff_isMulCommutative P.X).mpr
    intro Y
    refine ⟨⟨?_⟩⟩
    intro x y
    apply Fan.IsLimit.hom_ext h
    intro i
    change (x * y) ≫ π i = (y * x) ≫ π i
    rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]
  exact ⟨P.X, P.grp, hc, π, hp, ⟨h⟩⟩

theorem powerObject {K : Type} [Field K] (A : AbelianVariety K) (I : Type) [Fintype I] :
    ∃ (X : Over (Spec (.of K))) (_ : GrpObj X) (_ : IsCommMonObj X)
      (π : I → (X ⟶ A.variety)), (∀ i, IsMonHom (π i)) ∧
        Nonempty (IsLimit (Fan.mk (f := fun _ : I => A.variety) X π)) :=
  powerObject_aux A.variety I

end Q484.Rank
