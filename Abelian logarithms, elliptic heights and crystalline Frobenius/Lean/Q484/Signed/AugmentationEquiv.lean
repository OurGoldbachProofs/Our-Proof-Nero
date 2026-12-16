import Q484.Signed.AugmentationSurj
import Q484.Signed.ElementaryCharacteristic
import Q484.Signed.LengthX
import Q484.Signed.LocalSurjEquiv

namespace Q484.Signed
open PowerSeries
open scoped TensorProduct Classical
attribute [local instance] lambdaNormalization

set_option maxHeartbeats 1600000 in
theorem augmentationEquiv (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] [Module (PowerSeries ℤ_[p]) M]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M]
    (E : M →ₗ[ℤ_[p]] M) (hE : ∀ x, E x = (X : PowerSeries ℤ_[p]) • x)
    {ξ : PowerSeries ℤ_[p]} (present : HasElementaryCharacteristic M ξ)
    {r : ℕ} (ho : ξ.order = ↑r)
    (hr : r ≤ Module.finrank ℤ_[p] (M ⧸ LinearMap.range E))
    {P : Ideal (PowerSeries ℤ_[p])} [P.IsPrime] (he : P = Ideal.span {X}) :
    Nonempty ((Localization P.primeCompl ⊗[PowerSeries ℤ_[p]] M) ≃ₗ[Localization P.primeCompl]
      (Fin r → Localization P.primeCompl ⧸
        Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization P.primeCompl) X})) := by
  obtain ⟨f, hf⟩ := augmentationSurj p E hE hr
  refine localSurjResidue P.primeCompl X f hf (present.toLocal.length_X ho he) ?_
  have h : IsLocalCharacteristic
      (Fin r → PowerSeries ℤ_[p] ⧸ Ideal.span {(X : PowerSeries ℤ_[p])})
      ((X : PowerSeries ℤ_[p]) ^ r) := by
    simpa using (isLocalCharacteristic_pi (fun _ : Fin r =>
      isLocalCharacteristic_cyclic (X_ne_zero (R := ℤ_[p]))))
  refine h.length_X ?_ he
  refine order_eq_nat.mpr ⟨?_, ?_⟩
  · simp
  · intro k hk
    simp [coeff_X_pow, Nat.ne_of_lt hk, (Nat.ne_of_lt hk).symm]

end Q484.Signed
