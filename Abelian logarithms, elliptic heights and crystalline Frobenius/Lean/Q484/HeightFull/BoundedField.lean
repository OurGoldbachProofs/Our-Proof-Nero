import Q484.HeightFull.MinimalLabels
import Q484.Height.ColumnField
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper Q484.Crystal IntermediateField

variable {K L I A : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
  [LinearOrder I] [Fintype I] [AddCommGroup A]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]

def labelExponent (I : Type) [LinearOrder I] [Fintype I] : ℕ :=
  Fintype.card (MixedLabels I) ^ 2 + Fintype.card (MixedLabels I) + 1 + (2^2+2+1)

def IsColumnComposite (N : ℕ)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (D F : IntermediateField K L) : Prop :=
  ∃ q : fieldRows G L, N • q = restrictPoints G (fieldPointArrow K L) R ∧
    FiniteDimensional K (columnMinimal K L G B N q) ∧ Normal K (columnMinimal K L G B N q) ∧
    F = normalClosure K D L ⊔ columnMinimal K L G B N q
set_option maxHeartbeats 2400000 in
theorem bounded_column_field (N : ℕ) [NeZero N]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Lˣ) →+ fieldRows G L) (p : fieldRows G L →+ (I → A))
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (div : Function.Surjective (fun a : A => N • a))
    (identify : fieldRows B L ≃+ A) (β : killedBy N A ≃+ ZMod N × ZMod N)
    (D : IntermediateField K L) [FiniteDimensional K D] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
      Module.finrank K F ≤ Module.finrank K (normalClosure K D L) * N ^ labelExponent I ∧
      IsColumnComposite G B N R D F ∧
      ∃ Q : schemePoints G (Over.mk (fieldSpecMap K F)),
        N • Q = restrictPoints G (fieldPointArrow K F) R ∧
        Function.Surjective (torsionProjection N (towerPoints K F L G)) ∧
        Function.Surjective (torsionProjection N (towerPoints K F L B)) := by
  have : Normal K L := normal_iff.mpr fun z =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral, IsAlgClosed.splits _⟩
  letI : IsGalois K L := ⟨⟩
  obtain ⟨q,hq,fin,normal,_,degree,_⟩ := minimal_label_field G B N R i p hi hp hex div identify β
  let F := normalClosure K D L ⊔ columnMinimal K L G B N q
  have hle : columnMinimal K L G B N q ≤ F := le_sup_right
  refine ⟨F,inferInstance,inferInstance,(le_normalClosure D).trans le_sup_left,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ degree),⟨q,hq,fin,normal,rfl⟩,?_⟩
  obtain ⟨splitG,splitB⟩ := (column_minimal_isLeast K L G B N q).1
  have liftG (y : fieldRows G L) (hy : N • y = N • q) : ∃ x, towerPoints K F L G x = y :=
    (descends_iff_coordinates _ y).mpr fun z hz =>
      hle ((descends_iff_coordinates _ y).mp (splitG y hy) hz)
  obtain ⟨Q,hQ⟩ := liftG q rfl
  refine column_split_field K F L G B N R q hq ⟨Q,hQ⟩ ?_ ?_
  · intro z
    obtain ⟨y,hy⟩ := liftG (z.val + q) (by rw [smul_add,show N • z.val = 0 from z.property,zero_add])
    exact ⟨y-Q,by rw [map_sub,hy,hQ,add_sub_cancel_right]⟩
  · intro z
    exact (descends_iff_coordinates _ z.val).mpr fun w hw =>
      hle ((descends_iff_coordinates _ z.val).mp (splitB z.val z.property) hw)

end Q484.Height

