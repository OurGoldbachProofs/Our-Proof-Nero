import Q473Plus.Effect.LevelPairing
namespace Q473Plus.Effect.Coleman
open Q473.Polar
variable {E G H Γ W : Type*} [Ring E] [StarRing E] [AddCommGroup G]
    [AddCommGroup H] [AddCommGroup W] {u P : ℕ}

def twistWeil (ρ : E →+* AddMonoid.End G) (B : E) (base : G →+ G →+ W) :
    G →+ G →+ W where
  toFun x := (base x).comp (ρ B)
  map_zero' := by rw [map_zero]; rfl
  map_add' := by intros; rw [map_add]; rfl

theorem weil_shear (s : PolarPrime P) (Z : G →+ G)
    (hN : ∀ x : G, (3:ℕ)^u • x = 0) (hW : ∀ x : W, (3:ℕ)^u • x = 0)
    (σ : Γ → G ≃+ G) (hg : ∀ γ x, σ γ (Z x) = Z (σ γ x))
    (α : H ≃+ G × G) (e : H → H → W)
    (ρ : E →+* AddMonoid.End (G × G)) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = e x y)
    (adj : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (U B : E) (pull : star U * U = (s.p^2 : ℕ) • B)
    (num : ∀ x, ρ U x = polarNum s.p s.a s.c Z x) :
    ∃ T : G × G ≃+ G × G,
      (∀ γ x, ((σ γ).prodCongr (σ γ)) (T x) = T (((σ γ).prodCongr (σ γ)) x)) ∧
      (∀ x y, base (T.symm (α x)) (ρ B (T.symm (α y))) = e x y) ∧
      ∀ x, s.p • T x = ρ U x := by
  simp only [num]
  apply level_pairing s Z hN hW σ hg α e base (twistWeil ρ B base) standard
  intro x y
  rw [← num, ← num, adj]
  change base x ((ρ (star U) * ρ U) y) = (s.p^2 : ℕ) • base x (ρ B y)
  rw [← map_mul, pull, map_nsmul]
  change base x ((s.p^2 : ℕ) • ρ B y) = _
  rw [map_nsmul]

end Q473Plus.Effect.Coleman


