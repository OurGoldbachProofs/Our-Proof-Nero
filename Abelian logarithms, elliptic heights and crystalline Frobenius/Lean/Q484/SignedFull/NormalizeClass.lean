import Q484.SignedFull.Normalize

namespace Q484.Signed
open PowerSeries
open scoped Matrix

variable {L : Type*} [Field L]

theorem sprung_decompose (H : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (roots : Fin 2 → L) (f Z : Fin 2 → PowerSeries L)
    (hZ : Z 0 = (f ᵥ* H) 0) (hZ' : Z 1 = -(f ᵥ* H) 1) :
    ∀ j, acRootSeries (fun i => (roots i)⁻¹) Z j =
      f 0 * sprungColumns H roots 0 j + f 1 * sprungColumns H roots 1 j := by
  intro j
  simp only [acRootSeries, hZ, hZ', Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    sprungColumns, Matrix.of_apply, map_neg]
  ring

set_option maxHeartbeats 1200000 in
theorem sprung_same_class {p : ℕ} [Fact p.Prime] (φ : ℤ_[p] →+* L)
    {M D : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (κ : M) (restriction : M →ₗ[PowerSeries ℤ_[p]] D)
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (h g : PowerSeries ℤ_[p]) (e : ℕ) (roots : Fin 2 → L)
    (H : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (V Z f : Fin 2 → PowerSeries L)
    (coleman : ∀ i, PowerSeries.map φ (col i (restriction κ)) =
      C (φ ((p : ℤ_[p]) ^ e)) * f i)
    (fraction : ∀ i, V i * PowerSeries.map φ h =
      C (φ ((p : ℤ_[p]) ^ e)) * Z i * PowerSeries.map φ g)
    (decomp : ∀ j, acRootSeries (fun i => (roots i)⁻¹) Z j =
      f 0 * sprungColumns H roots 0 j + f 1 * sprungColumns H roots 1 j) :
    ∃ z : Fin 2 → PowerSeries L,
      (∀ j, acRootSeries (fun i => (roots i)⁻¹) V j * PowerSeries.map φ h =
        z j * PowerSeries.map φ g) ∧
      (∀ j, z j = C (φ ((p : ℤ_[p]) ^ e)) * acRootSeries (fun i => (roots i)⁻¹) Z j) ∧
      z = (fun i => PowerSeries.map φ (col i (restriction κ))) ᵥ* sprungColumns H roots := by
  refine ⟨fun j => C (φ ((p : ℤ_[p]) ^ e)) * acRootSeries (fun i => (roots i)⁻¹) Z j,
    ?_, fun j => rfl, ?_⟩
  · intro j
    simp only [acRootSeries]
    rw [add_mul, mul_assoc (C _) (V 1), fraction, fraction]
    ring
  · funext j
    rw [decomp]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, coleman]
    ring

end Q484.Signed
