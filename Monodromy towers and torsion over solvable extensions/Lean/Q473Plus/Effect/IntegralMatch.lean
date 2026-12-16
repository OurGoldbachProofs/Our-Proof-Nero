import Q473Plus.Effect.PositivePull
namespace Q473Plus.Effect.Coleman
open Q473.Polar
open scoped Matrix
variable {E Γ R G H Y : Type*} [Ring E] [StarRing E] [NormedRing R] [StarRing R]
  [NormedSpace ℚ R] [AddCommGroup G] [AddCommGroup H] {P u : ℕ}

theorem match_of_integral_lift (hu : 0 < u)
    (ρ : E →+* AddMonoid.End G) (ker : ∀ y, ρ y = 0 → ∃ z, y = (3:ℕ)^u • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x = σ a (ρ f ((σ a).symm x)))
    (adj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (hs : ∀ z ∈ L, star z ∈ L) (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (z : L)

    (tr : E →+ ℤ) (pos : ∀ x : E, x ≠ 0 → 0 < tr (star x * x))
    (T : PolarPrime P → G ≃+ G) (α : H ≃+ G)
    (equiv : ∀ s a x, σ a (T s x) = T s (σ a x))
    (point : PolarPrime P → Y)
    (classify : ∀ A : PolarPrime P → invariantRing γ, (∀ s, ι (A s) = pullbackMatrix z.val s) →
      ∀ s t, point s = point t → ∃ f : Eˣ,
      star (f:E) * (A t).val * (f:E) = (A s).val ∧
      ∀ w, ρ (f:E) ((T s).symm (α w)) = (T t).symm (α w))
    (s t : PolarPrime P) (eq : point s = point t) :
    ∃ F J : Matrix (Fin 4) (Fin 4) R, F*J = 1 ∧ J*F = 1 ∧
      (∀ i j, F i j ∈ L) ∧ (∀ i j, J i j ∈ L) ∧
      Fᴴ * pullbackMatrix z.val t * F = pullbackMatrix z.val s := by
  choose A pull positive using fun s : PolarPrime P =>
    lift_positive γ adj L hs ι inj lift invol tr pos z s
  exact geometric_match hu ρ ker σ γ compat adj L ι integral invol z.val A pull tr positive
    T α equiv point (classify A pull) s t eq

end Q473Plus.Effect.Coleman
