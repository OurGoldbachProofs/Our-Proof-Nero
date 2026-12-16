import Mathlib

namespace Q484.Geometry

variable (K R S : Type*) [CommRing K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]

/-- The Jacobi–Zariski sequence kills the two relative cotangent groups. -/
theorem formallyEtale_of_bijective_mapBaseChange [Algebra.FormallySmooth K S]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange K R S)) :
    Algebra.FormallyEtale R S := by
  constructor
  · refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective K R S x
    exact (KaehlerDifferential.exact_mapBaseChange_map K R S y).mpr (h.2 y)
  · refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx : Algebra.H1Cotangent.δ K R S x = 0 := by
      apply h.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange K R S _).mpr ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ K R S x).mp hx
    rw [Subsingleton.elim y 0, map_zero]

theorem etale_of_bijective_mapBaseChange [Algebra.FiniteType K R] [Algebra.Smooth K S]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange K R S)) :
    Algebra.Etale R S :=
  ⟨formallyEtale_of_bijective_mapBaseChange K R S h,
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation K R S⟩

end Q484.Geometry
