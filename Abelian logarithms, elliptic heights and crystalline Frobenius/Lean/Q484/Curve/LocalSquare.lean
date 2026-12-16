import Q484.Curve.Units
import Q484.Curve.TraceRank

namespace Q484.Curve

open Polynomial

variable {O K R F : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
  [Field K] [Algebra O K] [IsFractionRing O K] [CommRing R]
  [Field F] [Fintype F]

/-- A square root of an integral element in the fraction field is integral. -/
theorem square_to_reduction (q : O →+* R) (x : O)
    (h : IsSquare (algebraMap O K x)) : IsSquare (q x) := by
  obtain ⟨y, hy⟩ := h
  have hi : IsIntegral O y := by
    refine ⟨X ^ 2 - C x, monic_X_pow_sub_C x (by decide), ?_⟩
    simp [pow_two, hy]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : x = z * z := by
    apply IsFractionRing.injective O K
    rw [map_mul, hz, hy]
  exact ⟨q z, by rw [he, map_mul]⟩

/-- §12, 4533–4545. The two ring maps are the successive reductions
O → O/(4) → O/(2). The hypotheses record their kernels and surjectivity
of the first map. -/
theorem localFirstInjective (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (q : O →+* R) (ρ : R →+* F) (card : Fintype.card F = 32)
    (surj : Function.Surjective q)
    (four : ∀ x, q x = 0 ↔ (4 : O) ∣ x)
    (two : ∀ x, ρ (q x) = 0 ↔ (2 : O) ∣ x)
    (nz : (2 : O) ≠ 0)
    (t : O) (ht : t^5 = t^3 + 1)
    (coord : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] U)
    (kummer : ∀ a b : ZMod 2, coord (a,b) = 0 →
      IsSquare ((algebraMap O K t)^a.val * (algebraMap O K t - 1)^b.val)) :
    Function.Injective coord := by
  have h4 : (4 : R) = 0 := by
    simpa only [map_ofNat] using (four 4).mpr (dvd_refl _)
  have h2 : (2 : R) ≠ 0 := by
    intro he
    obtain ⟨z, hz⟩ := (four 2).mp (by rw [map_ofNat]; exact he)
    have eq : (1 : O) = 2 * z := by
      apply mul_left_cancel₀ nz
      linear_combination hz
    have bad := (two 1).mpr ⟨z, eq⟩
    simp at bad
  have ker : ∀ x, ρ x = 0 → ∃ y, x = 2 * y := by
    intro x
    obtain ⟨w, rfl⟩ := surj x
    intro h
    obtain ⟨y, hy⟩ := (two w).mp h
    exact ⟨q y, by rw [hy, map_mul, map_ofNat]⟩
  apply firstCoordinatesInjective (q t) (by simpa using congrArg q ht)
    h4 h2 (residue_pow31 card ρ ker) coord
  intro a b h
  have hs : IsSquare (algebraMap O K (t^a.val * (t - 1)^b.val)) := by
    simpa only [map_mul, map_pow, map_sub, map_one] using kummer a b h
  simpa only [map_mul, map_pow, map_sub, map_one] using square_to_reduction q _ hs

end Q484.Curve
