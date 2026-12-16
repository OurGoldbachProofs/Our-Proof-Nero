import Q484.Crystal.ChartPoints
import Q484.Crystal.ChartParameter
import Q484.Crystal.LevelFibres
import Q484.Crystal.JFinite

namespace Q484.Crystal

/-- A nonzero local parameter and finite full-level fibres force a
transcendental generic j on a finite-type integral affine chart. -/
theorem full_level_generic_j {k R L : Type*} [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field L] [Algebra k L] (x : R →ₐ[k] k) (z : R) (hn : z ≠ 0) (hz : x z = 0)
    (j : R) (i : R →ₐ[k] L) (hi : Function.Injective i)
    (T : k → Type*) [∀ b, Finite (T b)]
    (basis : ∀ b, {φ : R →ₐ[k] k // φ j = b} → T b × T b)
    (rigid : ∀ b, Function.Injective (basis b)) :
    Transcendental k (i j) := by
  let : Infinite (R →ₐ[k] k) :=
    chart_points_infinite z (transcendental_chart_parameter x z hn hz)
  exact generic_j_of_finite_fibres j i hi
    (finite_level_fibres (fun φ : R →ₐ[k] k => φ j) T basis rigid)

open CategoryTheory

theorem generic_j_from_fine_moduli {k R L C : Type*} [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field L] [Algebra k L] (x : R →ₐ[k] k) (z : R) (hn : z ≠ 0) (hz : x z = 0)
    (j : R) (i : R →ₐ[k] L) (hi : Function.Injective i)
    [Category C] (E : (R →ₐ[k] k) → C) (T : C ⥤ Type*)
    [∀ φ, Finite (T.obj (E φ))] (P Q : ∀ φ, T.obj (E φ))
    (same : ∀ φ ψ : R →ₐ[k] k, φ j = ψ j → Nonempty (E φ ≅ E ψ))
    (fine : ∀ φ ψ, ∀ f : E φ ≅ E ψ,
      T.map f.hom (P φ) = P ψ → T.map f.hom (Q φ) = Q ψ → φ = ψ) :
    Transcendental k (i j) := by
  let : Infinite (R →ₐ[k] k) :=
    chart_points_infinite z (transcendental_chart_parameter x z hn hz)
  apply generic_j_of_finite_fibres j i hi
  intro b
  let F := {φ : R →ₐ[k] k // φ j = b}
  let : ∀ φ : F, Finite (T.obj (E φ.val)) := fun φ => inferInstance
  exact finite_of_level_classification (fun φ : F => E φ.val) T
    (fun φ => P φ.val) (fun φ => Q φ.val)
    (fun φ ψ => same _ _ (φ.property.trans ψ.property.symm))
    (fun φ ψ f hp hq => Subtype.ext (fine _ _ f hp hq))

end Q484.Crystal

