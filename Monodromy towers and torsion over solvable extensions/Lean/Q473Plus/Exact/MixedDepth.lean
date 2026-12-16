import Q473Plus.Exact.Normalized
namespace Q473Plus.Exact
open Filter

theorem mixed_depth {S I : Type} [Finite S] (u : ℕ → S) (D : ℕ → I → ℤ)
    (moving : I → Prop) (fixed : ∀ i, ¬ moving i → ∀ᶠ n in atTop, D n i = 0)
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M) (scale : ({i // moving i} → ℤ) → M →ₗ[R] M)
    (act : ∀ a b x, scale a (scale b x) = scale (a+b) x) (unit : ∀ x, scale 0 x = x)
    (compat : ∀ a x y, B (scale a x) (scale a y) = scale (a+a) (B x y))
    (F : S → Submodule R M) (inj : Function.Injective F)
    (depth : Submodule R M → {i // moving i} → ℤ)
    (norm : ∀ s a, depth ((F s).map (scale a)) = a)
    (start : ℕ)
    (bracket : ∀ n ≥ start, (F (u (n+1))).map (scale (fun i => D (n+1) i.val)) =
      bracketSpan B ((F (u n)).map (scale (fun i => D n i.val))))
    (diverge : ∀ i, moving i → ∀ c : ℚ, ∃ k, ∀ n ≥ k, c < (D n i : ℚ)) :
    ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, u (n+q) = u n) ∧
      ∃ (ρ : I → ℚ) (β : I → ℕ → ℚ), (∀ i, 0 ≤ ρ i) ∧
        (∀ i, Function.Periodic (β i) q) ∧
        ∀ i, ∀ᶠ n in atTop, (D n i : ℚ) = ρ i * 2^n + β i n := by
  obtain ⟨q,hq,cycle,h⟩ := normalizedSpectrum B scale act unit compat F inj depth norm
    u (fun n i => D n i.val) start bracket (fun i => diverge i.val i.property)
  have all (i : I) : ∃ (r : ℚ) (b : ℕ → ℚ), 0 ≤ r ∧ Function.Periodic b q ∧
      ∀ᶠ n in atTop, (D n i : ℚ) = r * 2^n + b n := by
    by_cases hi : moving i
    · obtain ⟨r,b,hr,hb,he⟩ := h ⟨i,hi⟩
      exact ⟨r,b,hr.le,hb,he⟩
    · refine ⟨0,fun _ => 0,le_rfl,fun _ => rfl,?_⟩
      filter_upwards [fixed i hi] with n hn
      simp [hn]
  choose ρ β pos per law using all
  exact ⟨q,hq,cycle,ρ,β,pos,per,law⟩
end Q473Plus.Exact
