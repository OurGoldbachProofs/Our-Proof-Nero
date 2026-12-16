import Q473Plus.Exact.Bracket
import Q473Plus.Exact.Spectrum

namespace Q473Plus.Exact
open Filter

variable {R M I S : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Finite S]

theorem normalizedSpectrum
    (B : M →ₗ[R] M →ₗ[R] M) (D : (I → ℤ) → M →ₗ[R] M)
    (act : ∀ a b x, D a (D b x) = D (a+b) x) (unit : ∀ x, D 0 x = x)
    (scale : ∀ a x y, B (D a x) (D a y) = D (a+a) (B x y))
    (F : S → Submodule R M) (inj : Function.Injective F)
    (depth : Submodule R M → I → ℤ)
    (norm : ∀ s a, depth ((F s).map (D a)) = a)
    (u : ℕ → S) (d : ℕ → I → ℤ) (start : ℕ)
    (bracket : ∀ n ≥ start, (F (u (n+1))).map (D (d (n+1))) =
      bracketSpan B ((F (u n)).map (D (d n))))
    (diverge : ∀ i (c : ℚ), ∃ k, ∀ n ≥ k, c < (d n i : ℚ)) :
    ∃ p : ℕ, 0 < p ∧ (∀ᶠ n in atTop, u (n+p) = u n) ∧
      ∀ i, ∃ (r : ℚ) (b : ℕ → ℚ), 0 < r ∧ Function.Periodic b p ∧
        ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + b n := by
  have compose (L : Submodule R M) (a b : I → ℤ) :
      (L.map (D b)).map (D a) = L.map (D (a+b)) := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(act a b x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨D b x,⟨x,hx,rfl⟩,act a b x⟩
  have cancel (L : Submodule R M) (a : I → ℤ) :
      (L.map (D a)).map (D (-a)) = L := by
    rw [compose, neg_add_cancel, show D 0 = LinearMap.id by exact LinearMap.ext unit,
      Submodule.map_id]
  have transition (n : ℕ) (hn : n ≥ start) :
      (F (u (n+1))).map (D (-(d n+d n)+d (n+1))) = bracketSpan B (F (u n)) := by
    rw [← compose, bracket n hn, bracketMap B _ _ _ (scale (d n)), cancel]
  let offset := fun s => depth (bracketSpan B (F s))
  have increments (n : ℕ) (hn : n ≥ start) :
      -(d n+d n)+d (n+1) = offset (u n) := by
    unfold offset
    rw [← transition n hn, norm]
  have step : ∀ n ≥ start, ∀ m ≥ start, u n = u m → u (n+1) = u (m+1) := by
    intro n hn m hm h
    have e := transition n hn
    rw [increments n hn,h,← transition m hm,increments m hm] at e
    apply inj
    have eq := congrArg (fun L : Submodule R M => L.map (D (-offset (u m)))) e
    simpa only [cancel] using eq
  apply depthSpectrum u start step (fun i n => d n i) (fun i s => offset s i) _ diverge
  intro i n hn
  have h := congrFun (increments n hn) i
  simp only [Pi.add_apply,Pi.neg_apply] at h
  omega

end Q473Plus.Exact
