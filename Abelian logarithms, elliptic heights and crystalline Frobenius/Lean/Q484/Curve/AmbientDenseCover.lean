import Q484.Curve.DenseLogExtension
import Q484.Curve.AmbientDense
import Q484.Geometry.GlobalCover

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology
variable {F L : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [NontriviallyNormedField L] [CharZero L] [Algebra F L]
    {A : AbelianVariety F} (E : VectorExtension A)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]

include p in
theorem ambient_dense_cover
    (hd : DenseRange (restrictPoints E.total (fieldPointArrow F L)))
    (U : AddSubgroup (E.ambientPoints L)) (ho : IsOpen (U : Set (E.ambientPoints L)))
    (x : E.ambientPoints L) : ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  letI := E.ambientTopologicalAddGroup L
  apply dense_positive_multiple (S := Set.range (restrictPoints E.total (fieldPointArrow F L)))
    hd U ho _ x
  rintro _ ⟨y,rfl⟩
  exact E.cover_open_subgroup p U ho y

include p in
theorem ambient_quotient_torsion
    (hd : DenseRange (restrictPoints E.total (fieldPointArrow F L)))
    (U : AddSubgroup (E.ambientPoints L)) (ho : IsOpen (U : Set (E.ambientPoints L)))
    (x : E.ambientPoints L ⧸ U) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective U x
  obtain ⟨n,hn,hy⟩ := ambient_dense_cover E p hd U ho y
  refine ⟨n,hn,?_⟩
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hy

include p in
theorem ambient_affine_cover
    (h : ∀ (R : Type) [CommRing R] [Algebra F R] [Algebra.FiniteType F R] (x : R →ₐ[F] L),
      (fun a => x a) ∈ closure (Set.range (fun e : R →ₐ[F] F => fun a => algebraMap F L (e a))))
    (U : AddSubgroup (E.ambientPoints L)) (ho : IsOpen (U : Set (E.ambientPoints L)))
    (x : E.ambientPoints L) : ∃ n : ℕ, 0 < n ∧ n • x ∈ U :=
  ambient_dense_cover E p (ambient_dense E h) U ho x

include p in
theorem ambient_dense_log_extension
    {V : Type*} [AddCommGroup V] [Module L V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (hd : DenseRange (restrictPoints E.total (fieldPointArrow F L)))
    (U : AddSubgroup (E.ambientPoints L)) (ho : IsOpen (U : Set (E.ambientPoints L)))
    (l : U →+ V) (hl : Continuous l) :
    ∃ f : E.ambientPoints L →+ V, Continuous f ∧ (∀ x : U, f x = l x) ∧
      ∀ g : E.ambientPoints L →+ V, (∀ x : U, g x = l x) → g = f := by
  letI := E.ambientTopologicalAddGroup L
  refine dense_log_extension L (S := Set.range (restrictPoints E.total (fieldPointArrow F L)))
    hd U ho ?_ l hl
  rintro _ ⟨y,rfl⟩
  exact E.cover_open_subgroup p U ho y

end Q484.Curve
