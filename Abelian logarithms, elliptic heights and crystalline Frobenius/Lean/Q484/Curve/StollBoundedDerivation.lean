import Mathlib

namespace Q484.Curve
variable {k R F : Type*} [Field k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] [Algebra k R] [Algebra R F]
    [Algebra k F] [IsScalarTower k R F]

theorem stollBoundedDerivation (π : R) (irr : Irreducible π)
    (res : ∀ r : R, ∃ c : k, π ∣ r - algebraMap k R c)
    (δ : Derivation k F F) (norm : δ (algebraMap R F π) = 1)
    (bound : ∃ d : R, d ≠ 0 ∧ ∀ r : R, ∃ y : R,
      algebraMap R F d * δ (algebraMap R F r) = algebraMap R F y) :
    ∀ r : R, ∃ y : R, δ (algebraMap R F r) = algebraMap R F y := by
  obtain ⟨d,hd,h⟩ := bound
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd irr
  have hpow : ∀ r : R, ∃ y : R,
      algebraMap R F π ^ n * δ (algebraMap R F r) = algebraMap R F y := by
    intro r
    obtain ⟨y,hy⟩ := h r
    refine ⟨u.inv * y,?_⟩
    rw [map_mul,← hy,← mul_assoc,← map_mul,hu,← mul_assoc,u.inv_val,one_mul,map_pow]
  clear hu h
  induction n with
  | zero => simpa only [pow_zero,one_mul] using hpow
  | succ n ih =>
    apply ih
    intro r
    obtain ⟨c,s,hs⟩ := res r
    obtain ⟨y,hy⟩ := hpow s
    refine ⟨y + π ^ n * s,?_⟩
    rw [sub_eq_iff_eq_add.mp hs,map_add,map_mul,← IsScalarTower.algebraMap_apply k R F,
      map_add,δ.map_algebraMap,add_zero,δ.leibniz,smul_eq_mul,smul_eq_mul,norm,
      map_add,map_mul,map_pow,← hy,pow_succ]
    ring

end Q484.Curve

