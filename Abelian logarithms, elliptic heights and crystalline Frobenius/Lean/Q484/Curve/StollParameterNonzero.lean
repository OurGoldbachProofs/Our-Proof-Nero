import Q484.Curve.CurveConstants

namespace Q484.Curve

theorem stollParameterNonzero {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hk : Algebra.trdeg k F ≤ 1)
    (δ : Derivation k F F) (t : F) (ht : δ t = 1) (π : F)
    (hπ : π ∉ Set.range (algebraMap k F)) : δ π ≠ 0 := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hd : δ ≠ 0 := by
    intro h
    rw [h] at ht
    exact zero_ne_one ht
  intro h
  obtain ⟨b,hb⟩ := curve_derivation_constants hk δ hd π h
  exact hπ ⟨b,hb.symm⟩

theorem stollIrreducibleNonconstant (k F : Type*) [Field k] [Field F] [Algebra k F]
    {R : Type*} [CommRing R] [IsDomain R] [Algebra k R] [Algebra R F]
    [IsScalarTower k R F] [IsFractionRing R F] (π : R) (hπ : Irreducible π) :
    algebraMap R F π ∉ Set.range (algebraMap k F) := by
  rintro ⟨b,hb⟩
  rw [IsScalarTower.algebraMap_apply k R F] at hb
  have e := IsFractionRing.injective R F hb
  by_cases h : b = 0
  · rw [h,map_zero] at e
    exact hπ.ne_zero e.symm
  · exact hπ.not_isUnit (e ▸ (isUnit_iff_ne_zero.mpr h).map (algebraMap k R))

theorem stollIrreducibleDerivative {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] {R : Type*} [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    (hk : Algebra.trdeg k F ≤ 1) (δ : Derivation k F F) (t : F) (ht : δ t = 1)
    (π : R) (hπ : Irreducible π) : δ (algebraMap R F π) ≠ 0 :=
  stollParameterNonzero hk δ t ht _ (stollIrreducibleNonconstant k F π hπ)

end Q484.Curve
