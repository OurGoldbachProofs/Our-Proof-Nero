import Mathlib

namespace Q484.Signed
open scoped TensorProduct

variable {G B : Type*} [AddCommGroup G] [AddCommGroup B]

/-- The integer in the last hypothesis is the action of the rational
endomorphism dual ∘ g. Only this instance of the endomorphism theorem is needed. -/
theorem velo_ratio (f g : G →+ B) (dual : B →+ G) (n : ℕ) (hn : 0 < n)
    (hd : ∀ y, f (dual y) = n • y)
    (he : ∃ m : ℤ, ∀ x, dual (g x) = m • x) :
    ∃ q : ℚ, g.toIntLinearMap.baseChange ℚ = q • f.toIntLinearMap.baseChange ℚ := by
  obtain ⟨m, hm⟩ := he
  have eq (x : G) : n • g x = m • f x := by rw [← hd, hm, map_zsmul]
  have lift (z : ℚ ⊗[ℤ] G) :
      (n : ℚ) • g.toIntLinearMap.baseChange ℚ z =
        (m : ℚ) • f.toIntLinearMap.baseChange ℚ z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, smul_add, smul_add, hx, hy]
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
      exact ((map_nsmul (TensorProduct.mk ℤ ℚ B a) n (g x)).symm.trans
        (congrArg (TensorProduct.mk ℤ ℚ B a) (eq x))).trans
          (map_zsmul (TensorProduct.mk ℤ ℚ B a) m (f x))
  refine ⟨(n : ℚ)⁻¹ * m, LinearMap.ext fun z => ?_⟩
  rw [LinearMap.smul_apply, mul_smul, ← lift, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Applying the scalar comparison in both directions also handles rank zero. -/
theorem velo_ratio_nonzero (f g : G →+ B) (d e : B →+ G) (n k : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hd : ∀ y, f (d y) = n • y) (he : ∀ y, g (e y) = k • y)
    (h₁ : ∃ m : ℤ, ∀ x, d (g x) = m • x) (h₂ : ∃ m : ℤ, ∀ x, e (f x) = m • x) :
    ∃ q : ℚ, q ≠ 0 ∧ g.toIntLinearMap.baseChange ℚ = q • f.toIntLinearMap.baseChange ℚ := by
  obtain ⟨q, hq⟩ := velo_ratio f g d n hn hd h₁
  by_cases h : q = 0
  · obtain ⟨r, hr⟩ := velo_ratio g f e k hk he h₂
    rw [h, zero_smul] at hq
    rw [hq, smul_zero] at hr
    exact ⟨1, one_ne_zero, by rw [hq, hr, one_smul]⟩
  exact ⟨q, h, hq⟩

theorem velo_ratio_subspace (f g : G →+ B) (d e : B →+ G) (n k : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hd : ∀ y, f (d y) = n • y) (he : ∀ y, g (e y) = k • y)
    (h₁ : ∃ m : ℤ, ∀ x, d (g x) = m • x) (h₂ : ∃ m : ℤ, ∀ x, e (f x) = m • x)
    (U : Submodule ℚ (ℚ ⊗[ℤ] G)) :
    U.map (g.toIntLinearMap.baseChange ℚ) = U.map (f.toIntLinearMap.baseChange ℚ) := by
  obtain ⟨q, hq, eq⟩ := velo_ratio_nonzero f g d e n k hn hk hd he h₁ h₂
  rw [eq]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨q • x, U.smul_mem q hx, by rw [map_smul, LinearMap.smul_apply]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨q⁻¹ • x, U.smul_mem _ hx, by
      rw [LinearMap.smul_apply, map_smul, smul_inv_smul₀ hq]⟩

end Q484.Signed
