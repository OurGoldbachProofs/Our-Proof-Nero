import Q484.Rank.ClosedRealization
import Q484.Rank.ReducedProduct
import Q484.Rank.ClosedGroupObject
import Q484.Geometry.AbelianTopology

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski

theorem closed_subgroup {K : Type} [Field K] [IsAlgClosed K] (A : AbelianVariety K)
    (H : AddSubgroup A.points) (hH : IsClosed (H : Set A.points)) :
    ∃ (X : Over (Spec (.of K))) (_ : GrpObj X) (_ : IsCommMonObj X)
      (i : X ⟶ A.variety), IsMonHom i ∧ IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsReduced X.left ∧ IsProper X.hom ∧
      ∀ x : A.points, x ∈ H ↔ ∃ y : fieldSource K ⟶ X, y ≫ i = x.toMul := by
  obtain ⟨X,i,hi,hr,h⟩ := closedRealization A H hH
  have hp : IsProper X.hom := by rw [← Over.w i]; infer_instance
  have hmono : Mono i := by
    constructor
    intro Y a b he
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact congrArg (fun g : Y ⟶ A.variety => g.left) he
  have hfinite : LocallyOfFiniteType (X ⊗ X).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have hred := reduced_product X
  have mem (x : fieldSource K ⟶ X) : Additive.ofMul (x ≫ i) ∈ H :=
    (h _).mpr ⟨x,rfl⟩
  obtain ⟨one,hone⟩ := (h 0).mp H.zero_mem
  obtain ⟨mul,hmul⟩ := closedLift i ((fst X X ≫ i) * (snd X X ≫ i)) (by
    intro y
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc]
    exact (h _).mp (H.add_mem (mem (y ≫ fst X X)) (mem (y ≫ snd X X))))
  obtain ⟨inv,hinv⟩ := closedLift i i⁻¹ (by
    intro y
    rw [GrpObj.comp_inv]
    exact (h _).mp (H.neg_mem (mem y)))
  obtain ⟨g,c,hm⟩ := closedGroupObject i one mul inv hone hmul hinv
  exact ⟨X,g,c,i,hm,hi,hr,hp,h⟩

end Q484.Rank
