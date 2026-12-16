import Q484.Height.ColumnField
import Q484.Height.ColumnSplitField
import Q484.Height.FiniteSplit

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height
open Q484.Geometry Q484.Readout

variable {K L I J A A₀ : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  [IsAlgClosed L] [CharZero L] [Finite I] [Finite J] [AddCommGroup A] [AddCommGroup A₀]
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  [GrpObj B₀] [IsCommMonObj B₀] [LocallyOfFiniteType B₀.hom]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]

local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

/-- All marked division points and both graded groups split over one
normal finite extension containing any specified finite ground field. -/
theorem exists_curve_column_field (N : ℕ) [NeZero N]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → A))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : Function.Surjective (fun a : A => N • a)) [Finite (killedBy N A)]
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ A₀) [Finite (killedBy N A₀)]
    (D : IntermediateField K L) [FiniteDimensional K D] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
      ∃ Q : schemePoints G (Over.mk (fieldSpecMap K F)),
        N • Q = restrictPoints G (fieldPointArrow K F) R ∧
        Function.Surjective (torsionProjection N (towerPoints K F L G)) ∧
        Function.Surjective (torsionProjection N (towerPoints K F L B)) ∧
        Function.Surjective (torsionProjection N (towerPoints K F L B₀)) := by
  letI : Finite (killedBy N (schemePoints B₀ (Over.mk (fieldSpecMap K L)))) :=
    Finite.of_injective (torsionProjection N b₀.toAddMonoidHom)
      (fun _ _ h => Subtype.ext (b₀.injective (congrArg Subtype.val h)))
  obtain ⟨M,hM,hDM,x,hx⟩ := Q484.Spread.exists_finite_points B₀.hom
    (fun z : killedBy N (schemePoints B₀ (Over.mk (fieldSpecMap K L))) => z.val.toMul.left)
    (fun z => Over.w z.val.toMul) D
  obtain ⟨F,hF,hn,hMF,Q,hQ,hG,hB⟩ := exists_column_field G B N R i π hi hπ hex div b M
  refine ⟨F,hF,hn,hDM.trans hMF,Q,hQ,hG,hB,split_torsion_onto K F L B₀ N ?_⟩
  intro z
  let j := CommRingCat.ofHom (IntermediateField.inclusion hMF).toRingHom
  have h : (Spec.map j ≫ x z) ≫ B₀.hom = fieldSpecMap K F := by
    rw [Category.assoc, (hx z).1]
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl
  refine ⟨Additive.ofMul (Over.homMk (Spec.map j ≫ x z) h), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change fieldSpecMap F L ≫ Spec.map j ≫ x z = z.val.toMul.left
  rw [← Category.assoc]
  unfold fieldSpecMap
  rw [← Spec.map_comp]
  exact (hx z).2

end Q484.JointCrystal
