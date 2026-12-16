import Q484.HeightFull.AlgebraicLocal

namespace Q484.Height
open IsDiscreteValuationRing

variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W] [IsDiscreteValuationRing W]

omit [IsDiscreteValuationRing W] in
theorem algebraicLocal_irreducible (π : algebraicLocal W) (hπ : Irreducible (π : W)) :
    Irreducible π := by
  refine ⟨fun h => hπ.not_isUnit ((algebraicLocal_unit π).mp h), ?_⟩
  intro a b he
  have h : (π : W) = (a : W) * (b : W) := congrArg Subtype.val he
  exact (hπ.isUnit_or_isUnit h).imp (algebraicLocal_unit a).mpr (algebraicLocal_unit b).mpr

theorem algebraicLocal_dvr (π : algebraicLocal W) (hπ : Irreducible (π : W)) :
    IsDiscreteValuationRing (algebraicLocal W) := by
  apply ofHasUnitMulPowIrreducibleFactorization
  refine ⟨π, algebraicLocal_irreducible π hπ, ?_⟩
  intro x hx
  have hx' : (x : W) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨n, hn⟩ := associated_pow_irreducible hx' hπ
  obtain ⟨u, hu⟩ := hn.symm
  have ha : IsAlgebraic ℤ (u : W) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hπ.ne_zero))
      (show IsAlgebraic ℤ ((π : W) ^ n) from (π ^ n).property)
      (by rw [hu]; exact x.property)
  let y : algebraicLocal W := ⟨u, ha⟩
  have hy : IsUnit y := (algebraicLocal_unit y).mpr u.isUnit
  exact ⟨n, hy.unit, Subtype.ext hu⟩

end Q484.Height

