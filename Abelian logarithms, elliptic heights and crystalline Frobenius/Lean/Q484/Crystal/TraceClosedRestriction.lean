import Q484.Crystal.TraceSchemeLocal
import Q484.Crystal.TraceAwaySurj

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem trace_closed_preimage {R T : Type u} [CommRing R] [CommRing T]
    (π : Spec (.of R) ⟶ Spec (.of T)) [IsClosedImmersion π] :
    Function.Surjective (Spec.preimage π).hom := by
  intro x
  obtain ⟨y,hy⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine π).2
    ((Scheme.ΓSpecIso (.of R)).inv x)
  refine ⟨(Scheme.ΓSpecIso (.of T)).hom y,?_⟩
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).1
  have e : Spec.preimage π ≫ (Scheme.ΓSpecIso (.of R)).inv =
      (Scheme.ΓSpecIso (.of T)).inv ≫ π.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality,Spec.map_preimage]
  exact (ConcreteCategory.congr_hom e ((Scheme.ΓSpecIso (.of T)).hom y)).trans
    ((congrArg (fun z => π.appTop z)
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of T)).hom_inv_id y)).trans hy)

theorem trace_closed_restriction (k : Type*) [Field k]
    {D T : Type u} [CommRing D] [CommRing T] [Algebra k D] [Module.Finite k D]
    {X : Scheme.{u}} (ι : Spec (.of D) ⟶ X) [IsClosedImmersion ι]
    (j : Spec (.of T) ⟶ X) [IsOpenImmersion j] (s : D)
    (π : Spec (.of (Localization.Away s)) ⟶ Spec (.of T))
    (h : π ≫ j = traceAway s ≫ ι) :
    Function.Surjective (Spec.preimage π).hom := by
  haveI : IsClosedImmersion (traceAway s) :=
    IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (algebraMap D (Localization.Away s)))
      (trace_away_surj k s (Localization.Away s))
  haveI : IsClosedImmersion (π ≫ j) := by rw [h]; infer_instance
  haveI : IsClosedImmersion π := IsClosedImmersion.of_comp π j
  exact trace_closed_preimage π

end Q484.Crystal
