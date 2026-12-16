import Q484.Height.ColumnDivision
import Q484.Height.ColumnSplitField
import Q484.Height.FiniteSplit

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout

variable {K L I J A : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  [IsAlgClosed L] [CharZero L] [Finite I] [Finite J] [AddCommGroup A]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]

local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

/-- All marked division points and both graded groups split over one
normal finite extension containing any specified finite ground field. -/
theorem exists_column_field (N : ℕ) [NeZero N]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → A))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : Function.Surjective (fun a : A => N • a)) [Finite (killedBy N A)]
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (D : IntermediateField K L) [FiniteDimensional K D] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
      ∃ Q : schemePoints G (Over.mk (fieldSpecMap K F)),
        N • Q = restrictPoints G (fieldPointArrow K F) R ∧
        Function.Surjective (torsionProjection N (towerPoints K F L G)) ∧
        Function.Surjective (torsionProjection N (towerPoints K F L B)) := by
  let r := restrictPoints G (fieldPointArrow K L) R
  obtain ⟨⟨q,hq⟩,hf,_⟩ := column_division N i π hi hπ hex div r
  letI : Finite {x : ExtPts // N • x = r} := hf
  letI : Finite (killedBy N ExtPts) :=
    Finite.of_injective _ (columnDivisionFibre N r q hq).symm.injective
  letI : Finite (killedBy N (schemePoints B (Over.mk (fieldSpecMap K L)))) :=
    Finite.of_injective (torsionProjection N b.toAddMonoidHom)
      (fun _ _ h => Subtype.ext (b.injective (congrArg Subtype.val h)))
  let points : Option (killedBy N ExtPts) → ExtPts
    | none => q
    | some z => z.val
  obtain ⟨F,hF,hN,hD,hG,hB⟩ := exists_finite_split_pair G B points
    (fun z : killedBy N (schemePoints B (Over.mk (fieldSpecMap K L))) => z.val) D
  exact ⟨F,hF,hN,hD,column_split_field K F L G B N R q hq (hG none) (fun z => hG (some z)) hB⟩

end Q484.Height
