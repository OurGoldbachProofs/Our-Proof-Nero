import Mathlib
open scoped NumberField
namespace Q484.Height

theorem exists_fractionModel (K Ω : Type*) [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    [Algebra.IsAlgebraic ℤ O] (base : 𝓞 K →+* O) :
    ∃ (H : IntermediateField K Ω) (_ : Algebra O H), IsFractionRing O H ∧
      ∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K) := by
  let _ : Algebra ℤ (FractionRing O) := Ring.toIntAlgebra _
  let i := (algebraMap O (FractionRing O)).comp base
  have hi : Function.Injective i := by
    refine (injective_iff_map_eq_zero i).mpr ?_
    intro x hx
    have h := congrArg i.toIntAlgHom (minpoly.aeval ℤ x)
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h
    change Polynomial.aeval (i x) _ = 0 at h
    rw [hx, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at h
    have hz : (minpoly ℤ x).coeff 0 = 0 := by simpa using h
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_zero]
    apply (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral (R := ℚ)
      (algebraMap (𝓞 K) K x))).mp
    rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K
      (Algebra.IsIntegral.isIntegral (R := ℤ) x),
      Polynomial.coeff_map, hz, map_zero]
  let _ : Algebra K (FractionRing O) := (IsFractionRing.lift (K := K) hi).toAlgebra
  have ha (x : O) : IsAlgebraic K (algebraMap O (FractionRing O) x) :=
    IsAlgebraic.extendScalars (R := ℤ) (by exact Int.cast_injective)
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).algHom
        (algebraMap O (FractionRing O)).toIntAlgHom)
  have : Algebra.IsAlgebraic K (FractionRing O) := by
    constructor
    intro z
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective O z
    exact mem_algebraicClosure_iff.mp ((algebraicClosure K (FractionRing O)).div_mem
      (mem_algebraicClosure_iff.mpr (ha x)) (mem_algebraicClosure_iff.mpr (ha y)))
  let f : FractionRing O →ₐ[K] Ω := IsAlgClosed.lift
  let e := f.equivFieldRange
  let _ : Algebra O f.fieldRange := (e.toRingEquiv.toRingHom.comp
    (algebraMap O (FractionRing O))).toAlgebra
  refine ⟨f.fieldRange, inferInstance, IsFractionRing.of_algEquiv
    (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun _ => rfl)), ?_⟩
  intro x
  change e (i x) = _
  rw [← IsFractionRing.lift_algebraMap (K := K) hi x]
  exact e.commutes (x : K)

end Q484.Height
