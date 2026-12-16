import Q484.Signed.DirectionGlobal
import Q484.Signed.DirectionSubbasis

namespace Q484.Signed
open Module
open scoped Classical

variable {E L κ ν : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
  [Field L] [CharZero L] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  (q : E →ₗ[ℚ] L) (H : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, H x y = H y x)
  (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries q H hs b))
  {U V : Submodule ℚ E} (c : Basis κ ℚ U) (d : Basis ν ℚ V)

theorem basisPR_same (d' : Basis ν ℚ U) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ u, basisPR q H c u = algebraMap ℚ L (a ^ 2) * basisPR q H d' u := by
  obtain ⟨w, s, _, hu, _, _⟩ := simultaneous_adapted_basis U U
  obtain ⟨x, hx, hc⟩ := basisPR_adapted q H w s hu c
  obtain ⟨y, hy, hd⟩ := basisPR_adapted q H w s hu d'
  refine ⟨x / y, div_ne_zero hx hy, fun u => ?_⟩
  rw [hc u, hd u, map_pow, map_div₀, div_pow, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero 2 ((map_ne_zero_iff (algebraMap ℚ L) (algebraMap ℚ L).injective).mpr hy))]

include hs b hi in
theorem basisPR_cross_iff :
    basisPR q H c false * basisPR q H d true = basisPR q H c true * basisPR q H d false ↔
      U = V := by
  constructor
  · intro he
    by_contra hne
    obtain ⟨w, s, t, hu, hv, h⟩ := subspace_direction_global U V hne q H hs b hi
    have hne' := directionEntries_blocks q H hs w s t h
    obtain ⟨x, hx, hc⟩ := basisDirection_adapted q H w s hu c
    obtain ⟨y, hy, hd⟩ := basisDirection_adapted q H w t hv d
    simp only [basisPR_eq, Bool.false_eq_true, ↓reduceIte, hc, hd] at he
    apply hne'
    apply mul_left_cancel₀ (mul_ne_zero
      (pow_ne_zero 2 ((map_ne_zero_iff (algebraMap ℚ L) (algebraMap ℚ L).injective).mpr hx))
      (pow_ne_zero 2 ((map_ne_zero_iff (algebraMap ℚ L) (algebraMap ℚ L).injective).mpr hy)))
    linear_combination he
  · intro h
    subst V
    obtain ⟨_, _, he⟩ := basisPR_same q H c d
    rw [he false, he true]
    ring

include hs b hi in
theorem basisPR_projective_iff :
    (∃ a : L, a ≠ 0 ∧ ∀ u, basisPR q H c u = a * basisPR q H d u) ↔ U = V := by
  constructor
  · rintro ⟨a, _, ha⟩
    apply (basisPR_cross_iff q H hs b hi c d).mp
    rw [ha false, ha true]
    ring
  · intro h
    subst V
    obtain ⟨a, ha, he⟩ := basisPR_same q H c d
    exact ⟨_, (map_ne_zero_iff (algebraMap ℚ L) (algebraMap ℚ L).injective).mpr (pow_ne_zero 2 ha), he⟩

include hs b hi in
theorem basisPR_ne_zero (hu : U ≠ ⊥) : basisPR q H c ≠ 0 := by
  intro hz
  apply hu
  apply (basisPR_cross_iff q H hs b hi c (Module.finBasis ℚ (⊥ : Submodule ℚ E))).mp
  simp [hz]

end Q484.Signed
