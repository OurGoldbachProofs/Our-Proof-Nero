import Q473Plus.Effect.FixedMatrices
namespace Q473Plus.Effect.Coleman
open Q473.Polar
open scoped Matrix
variable {E Γ R G H Y : Type*} [Ring E] [StarRing E] [NormedRing R] [StarRing R]
  [NormedSpace ℚ R] [AddCommGroup G] [AddCommGroup H] {P u : ℕ}

theorem geometric_match (hu : 0 < u)
    (ρ : E →+* AddMonoid.End G) (ker : ∀ y, ρ y = 0 → ∃ z, y = (3:ℕ)^u • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x = σ a (ρ f ((σ a).symm x)))
    (adj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (z : R) (A : PolarPrime P → invariantRing γ)
    (pull : ∀ s, ι (A s) = pullbackMatrix z s)
    (tr : E →+ ℤ) (pos : ∀ s x, x ≠ 0 → 0 < tr (star x * (A s).val * x))
    (T : PolarPrime P → G ≃+ G) (α : H ≃+ G)
    (equiv : ∀ s a x, σ a (T s x) = T s (σ a x))
    (point : PolarPrime P → Y)
    (classify : ∀ s t, point s = point t → ∃ f : Eˣ,
      star (f:E) * (A t).val * (f:E) = (A s).val ∧
      ∀ w, ρ (f:E) ((T s).symm (α w)) = (T t).symm (α w))
    (s t : PolarPrime P) (eq : point s = point t) :
    ∃ F J : Matrix (Fin 4) (Fin 4) R, F*J = 1 ∧ J*F = 1 ∧
      (∀ i j, F i j ∈ L) ∧ (∀ i j, J i j ∈ L) ∧
      Fᴴ * pullbackMatrix z t * F = pullbackMatrix z s := by
  obtain ⟨f,pol,mark⟩ := classify s t eq
  have fixed := marked_fixed hu ρ ker σ γ compat adj (A s).val (A t).val
    (A s).property (A t).property tr (pos t) (T s) (T t) α (equiv s) (equiv t) f pol mark
  rw [← pull, ← pull]
  exact matrices_of_fixed γ adj L ι integral invol (A s) (A t) f fixed pol

end Q473Plus.Effect.Coleman
