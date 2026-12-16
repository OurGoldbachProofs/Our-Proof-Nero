import Q484.Mixed.DivisionStage

open Q484.Geometry Q484.Readout CategoryTheory Filter
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem division_sequence {K L : Type} [Field K] [Field L] [Algebra K L]
    [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    {A : AbelianVariety K} (E : VectorExtension A) (T : Type)
    [Finite T] (h : A.MilneFiniteFlat) (R : E.points × Additive (T → Kˣ))
    {I : Type} [Finite I] {C : Type*} [AddCommGroup C]
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (kinjE : Function.Injective kE) (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r) :
    ∃ F : ℕ → IntermediateField K L, (∀ r, FiniteDimensional K (F r)) ∧
      (∀ r, Normal K (F r)) ∧ ∃ Q : ∀ r, vectorPoints E T (F r),
      ∀ᶠ r in atTop, N r • Q r = vectorMarked E T R ∧
        (∀ y, N r • y = 0 → ∃ x, towerPoints K (F r) L E.total x = y) ∧
        (∀ z : Lˣ, z ^ N r = 1 → ∃ u : (F r)ˣ,
          Units.map (algebraMap (F r) L).toMonoidHom u = z) := by
  choose F hF hn hq he hμ using fun r =>
    division_stage E T h R expE onto ker kE kinjE (max (N r) 1)
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  choose Q hQ using hq
  refine ⟨F, hF, hn, Q, ?_⟩
  filter_upwards [hN] with r hr
  simpa only [max_eq_left (show 1 ≤ N r from hr)] using And.intro (hQ r) (And.intro (he r) (hμ r))

end Q484.Mixed

