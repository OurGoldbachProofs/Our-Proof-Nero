import Q473Plus.Cad.Retained

namespace Q473Plus.Cad

variable {k A L ι : Type*} [Field k] [Algebra ℚ k] [Ring A] [Algebra k A]
  [Algebra ℚ A] [IsScalarTower ℚ k A] [LieRing L] [LieAlgebra ℚ L]

/-- The pullback of the local ideal along the rational matrix
realization of the Lie algebra. -/
def rationalPart (f : L →ₗ[ℚ] A) (N : Submodule k A)
    (hb : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (hn : ∀ x : L, ∀ Y ∈ N, f x * Y - Y * f x ∈ N) :
    LieIdeal ℚ L :=
  { (N.restrictScalars ℚ).comap f with
    lie_mem := by
      intro x y hy
      change f ⁅x,y⁆ ∈ N
      rw [hb]
      exact hn x _ hy }

theorem retained_action (f : L →ₗ[ℚ] A) (N : Submodule k A)
    (hb : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (hn : ∀ x : L, ∀ Y ∈ N, f x * Y - Y * f x ∈ N)
    (I : ι → LieIdeal ℚ L) (ha : ∀ i, IsAtom (I i))
    (hvis : ∀ i, ∃ x ∈ I i, f x ∉ N)
    (hc : ∀ x ∈ (⨆ i, I i), (∀ y ∈ (⨆ i, I i), ⁅x,y⁆ = (0 : L)) → x = 0)
    (γ : L → L) (hs : ∀ x ∈ (⨆ i, I i), γ x ∈ (⨆ i, I i))
    (hd : ∀ x, f x - f (γ x) ∈ N) :
    ∀ x ∈ (⨆ i, I i), γ x = x := by
  refine trivial_on_retained (LieHom.id : L →ₗ⁅ℚ⁆ L) (rationalPart f N hb hn) I ha ?_ hc γ hs ?_
  · intro i hi
    obtain ⟨x, hx, hne⟩ := hvis i
    exact hne (hi hx)
  · intro x
    change f (x - γ x) ∈ N
    rw [map_sub]
    exact hd x

end Q473Plus.Cad
