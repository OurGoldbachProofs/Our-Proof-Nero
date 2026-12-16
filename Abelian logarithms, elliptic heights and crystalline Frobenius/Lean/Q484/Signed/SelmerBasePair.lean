import Q484.Signed.KummerLayerModel

namespace Q484.Signed

/-- Restriction of Kummer classes is adjoint to corestriction at fixed
coefficient exponent. The exponent n is independent of the base field. -/
theorem selmer_base_pair (p : ℕ) [Fact p.Prime]
    {J L : Type*} [AddCommGroup J] [AddCommGroup L]
    {U V U₀ V₀ : ℕ → Type*}
    [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    [∀ n, AddCommGroup (U₀ n)] [∀ n, AddCommGroup (V₀ n)]
    (proj : ∀ n, J →+ V n) (f : ∀ n, V n →+ U n →+ ZMod (p ^ n))
    (resK : ∀ n, L →+ U n) (integral : J → L →+ ℤ_[p])
    (res : ∀ n, U₀ n →+ U n) (baseK : ∀ n, L →+ U₀ n)
    (cor : ∀ n, V n →+ V₀ n) (base : ∀ n, J →+ V₀ n)
    (basePair : ∀ n, V₀ n →+ U₀ n →+ ZMod (p ^ n))
    (hres : ∀ n x, res n (baseK n x) = resK n x)
    (adj : ∀ n v u, f n v (res n u) = basePair n (cor n v) u)
    (compat : ∀ n j, cor n (proj n j) = base n j)
    (kummer : ∀ n j x, basePair n (base n j) (baseK n x) =
      PadicInt.toZModPow n (integral j x)) :
    ∀ n j x, f n (proj n j) (resK n x) = PadicInt.toZModPow n (integral j x) := by
  intro n j x
  rw [← hres, adj, compat, kummer]

end Q484.Signed
