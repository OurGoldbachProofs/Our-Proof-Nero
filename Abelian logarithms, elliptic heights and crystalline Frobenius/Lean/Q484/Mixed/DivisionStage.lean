import Q484.Mixed.NormalStage
import Q484.Mixed.VectorDivisible
import Q484.Mixed.FinitePeriods

open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem division_stage {A : AbelianVariety K} (E : VectorExtension A) (T : Type)
    [Finite T] (h : A.MilneFiniteFlat) (R : E.points × Additive (T → Kˣ))
    {I : Type} [Finite I] {C : Type*} [AddCommGroup C]
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (kinjE : Function.Injective kE)
    (N : ℕ) (hN : 0 < N) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ Normal K F ∧
      (∃ Q : vectorPoints E T F, N • Q = vectorMarked E T R) ∧
      (∀ y, N • y = 0 → ∃ x, towerPoints K F L E.total x = y) ∧
      (∀ z : Lˣ, z ^ N = 1 → ∃ u : Fˣ, Units.map (algebraMap F L).toMonoidHom u = z) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI := finite_period_torsion expE onto ker N
  letI : Finite {y : schemePoints E.total (Over.mk (fieldSpecMap K L)) // N • y = 0} :=
    Finite.of_injective (fun y => (⟨kE y.val, by rw [← map_nsmul, y.property, map_zero]⟩ :
      {z : C // N • z = 0})) (fun _ _ he => Subtype.ext (kinjE (congrArg Subtype.val he)))
  obtain ⟨Q, hq⟩ := vector_divisible (L := L) E T h N hN (vectorMarked E T R)
  obtain ⟨F, hf, hn, ⟨x, hx⟩, he, hμ⟩ := normal_stage E T N hN Q
  refine ⟨F, hf, hn, ⟨x, vectorTower_injective E T F L ?_⟩, he, hμ⟩
  rw [map_nsmul, hx, hq, vectorTower_marked]

end Q484.Mixed
