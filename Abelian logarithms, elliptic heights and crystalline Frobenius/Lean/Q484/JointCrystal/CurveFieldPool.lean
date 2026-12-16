import Q484.JointCrystal.CurveField
import Q484.JointCrystal.CurvePureTower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine

variable {K L I J : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  [IsAlgClosed L] [CharZero L] [DecidableEq L] [Algebra L ℂ] [Finite I] [Finite J]
  (W W₀ : WeierstrassCurve.Affine K) (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W L)
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  [GrpObj B₀] [IsCommMonObj B₀] [LocallyOfFiniteType B₀.hom]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]

local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
local notation "El" => Point (W.baseChange L)

include d₀ d₁ in
theorem curve_field_pool (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (D : ℕ → IntermediateField K L) [∀ t, FiniteDimensional K (D t)] :
    ∃ M : ℕ → IntermediateField K L, (∀ t, FiniteDimensional K (M t)) ∧
      (∀ t, Normal K (M t)) ∧ (∀ t, D t ≤ M t) ∧
      ∃ Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))),
        (∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
        (∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G))) ∧
        (∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B₀))) ∧
        (∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B))) := by
  letI : ∀ t, Finite (killedBy (N t) El) := fun t =>
    Finite.of_injective _ (d₁.basis (N t) (NeZero.ne _)).injective
  letI : ∀ t, Finite (killedBy (N t) (Point (W₀.baseChange L))) := fun t =>
    Finite.of_injective _ (d₀.basis (N t) (NeZero.ne _)).injective
  choose M hM using fun t => exists_curve_column_field G B B₀ (N t) R i π hi hπ hex
    (div _ (NeZero.pos _)) b₁ b₀ (D t)
  choose Q hQ using fun t => (hM t).2.2.2
  exact ⟨M,fun t => (hM t).1,fun t => (hM t).2.1,fun t => (hM t).2.2.1,Q,
    fun t => (hQ t).1,fun t => (hQ t).2.1,fun t => (hQ t).2.2.2,fun t => (hQ t).2.2.1⟩

end Q484.JointCrystal
