import Q484.Signed.DirectionRootFrob

namespace Q484.Signed
open PowerSeries
open scoped Matrix

variable {L : Type*} [Field L]

/-- Apply each normalized Frobenius functional to the same vector series
in the differential basis (ω, φω). -/
noncomputable def acRootSeries (ρ : Fin 2 → L) (V : Fin 2 → PowerSeries L) :
    Fin 2 → PowerSeries L := fun j => V 0 + C (ρ j) * V 1

theorem acRootSeriesCoeff (ρ : Fin 2 → L) (V : Fin 2 → PowerSeries L) (n : ℕ) (j : Fin 2) :
    signedRowCoeff n (acRootSeries ρ V) j =
      signedRowCoeff n V 0 + ρ j * signedRowCoeff n V 1 := by
  simp only [signedRowCoeff, acRootSeries, map_add, coeff_C_mul]

/-- The unit and normalization factor of the vector leading term are
common to both projections. -/
theorem acRootProjection {R : Type*} [CommRing R] (φ : R →+* L) (u : Rˣ)
    (p a : L) (ρ : Fin 2 → L) (V : Fin 2 → PowerSeries L) (n : ℕ)
    (x y factor : L) (hfactor : factor ≠ 0) (hp : p ≠ 0)
    (he : ∀ i, a * ρ i - p * ρ i ^ 2 = 1)
    (low : ∀ k < n, signedRowCoeff k V = 0)
    (ac : signedRowCoeff n V =
      (φ (u : R) * factor) • ((1 - !![0, -(1 / p); 1, a / p]) ^ 2 *ᵥ ![x, y])) :
    φ (u : R) * factor ≠ 0 ∧
    (∀ k < n, signedRowCoeff k (acRootSeries ρ V) = 0) ∧
    ∀ j, coeff n (acRootSeries ρ V j) =
      φ (u : R) * factor * ((1 - ρ j) ^ 2 * (x + ρ j * y)) := by
  refine ⟨mul_ne_zero (u.isUnit.map φ).ne_zero hfactor, ?_, ?_⟩
  · intro k hk
    funext j
    rw [acRootSeriesCoeff, low k hk]
    simp
  · intro j
    change signedRowCoeff n (acRootSeries ρ V) j = _
    rw [acRootSeriesCoeff, ac, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm (ρ j), ← mul_add]
    exact congrArg (φ (u : R) * factor * ·) (direction_frob_eval p a _ hp (he j) ![x, y])

end Q484.Signed
