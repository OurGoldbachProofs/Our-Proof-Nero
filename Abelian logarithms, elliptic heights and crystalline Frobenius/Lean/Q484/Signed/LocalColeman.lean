import Q484.Signed.Units

namespace Q484.Signed
open PowerSeries

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module (PowerSeries R) H]

theorem localColemanUnit (f : H →ₗ[PowerSeries R] PowerSeries R)
    (z : H) (hz : IsUnit (constantCoeff (f z))) : Function.Surjective f := by
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr hz
  intro y
  refine ⟨(y * ↑u⁻¹) • z, ?_⟩
  rw [map_smul, smul_eq_mul, ← hu, mul_assoc, Units.inv_mul, mul_one]

/-- A sufficient joint-image condition. Only the constant pair (u,v)
    is used, so the converse containment is unnecessary. -/
theorem localColemanProjection (f g : H →ₗ[PowerSeries R] PowerSeries R)
    {u v : R} (hu : IsUnit u) (hv : IsUnit v)
    (image : ∀ x y : PowerSeries R, v * constantCoeff x = u * constantCoeff y →
      ∃ z, f z = x ∧ g z = y) :
    Function.Surjective f ∧ Function.Surjective g := by
  obtain ⟨z, hz, hz'⟩ := image (C u) (C v) (by simp [mul_comm])
  exact ⟨localColemanUnit f z (by simpa [hz] using hu),
    localColemanUnit g z (by simpa [hz'] using hv)⟩

/-- Lines 3603–3611. The local quotient identification carries the
    localization of every global class to its Coleman value. -/
theorem localColemanQuotient {Λ M A : Type*} [CommRing Λ] [AddCommGroup M]
    [Module Λ M] [AddCommGroup A] [Module Λ A]
    (f : M →ₗ[Λ] Λ) (hf : Function.Surjective f) (loc : A →ₗ[Λ] M) :
    ∃ e : (M ⧸ LinearMap.ker f) ≃ₗ[Λ] Λ,
      e.toLinearMap.comp ((LinearMap.ker f).mkQ.comp loc) = f.comp loc := by
  refine ⟨f.quotKerEquivOfSurjective hf, ?_⟩
  ext x
  rfl

/-- Lines 3643–3651. This version needs a compatible local class
    with unit specialized pairing, in addition to the specialization
    formula. The formula on its own allows the zero map. -/
theorem localColemanSpecialization {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : ℤ) (ha : (p : ℤ) ∣ a) {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] (f g : M →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (pairing : M → ℤ_[p]) (z : M) (hz : IsUnit (pairing z))
    (sharp : ∀ x, constantCoeff (f x) =
      ((p : ℤ_[p]) - ((a : ℤ_[p]) - 1)^2) * pairing x)
    (flat : ∀ x, constantCoeff (g x) = ((2 : ℤ_[p]) - a) * pairing x) :
    Function.Surjective f ∧ Function.Surjective g := by
  obtain ⟨hu, hv, _⟩ := signedUnits hp a ha
  exact ⟨localColemanUnit f z (by rw [sharp]; exact hu.mul hz),
    localColemanUnit g z (by rw [flat]; exact hv.mul hz)⟩

end Q484.Signed
