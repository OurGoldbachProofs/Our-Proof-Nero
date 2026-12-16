import Mathlib

namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V I K : Type*} [AddCommGroup V] [Module ℤ_[p] V]

theorem scaleBack (D : (I → ℚ_[p]) → Module.End ℤ_[p] V)
    (unit : ∀ x, D 1 x = x) (act : ∀ a c x, D a (D c x) = D (a*c) x)
    (coord : I → K → V → ℚ_[p])
    (diag : ∀ a i j x, coord i j (D a x) = a i * coord i j x)
    (L : Submodule ℤ_[p] V) (d : I → ℤ)
    (upper : ∀ x ∈ L, ∀ i j, ‖coord i j x‖ ≤ ‖(p : ℚ_[p]) ^ d i‖)
    (hit : ∀ i, ∃ x ∈ L, ∃ j, ‖coord i j x‖ = ‖(p : ℚ_[p]) ^ d i‖) :
    let F := L.map (D fun i => ((p : ℚ_[p]) ^ d i)⁻¹)
    L = F.map (D fun i => (p : ℚ_[p]) ^ d i) ∧
    (∀ x ∈ F, ∀ i j, ‖coord i j x‖ ≤ 1) ∧
    (∀ i, ∃ x ∈ F, ∃ j, ‖coord i j x‖ = 1) := by
  let w := fun i => (p : ℚ_[p]) ^ d i
  let a := fun i => (w i)⁻¹
  have ne (i : I) : w i ≠ 0 := zpow_ne_zero _
    (show (p : ℚ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have undo (x : V) : D w (D a x) = x := by
    rw [act,show w*a = 1 from funext fun i => mul_inv_cancel₀ (ne i),unit]
  refine ⟨?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      exact ⟨D a x,⟨x,hx,rfl⟩,undo x⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
      exact (show y = x from (undo y).symm.trans h) ▸ hy
  · rintro _ ⟨x,hx,rfl⟩ i j
    change ‖coord i j (D a x)‖ ≤ 1
    rw [diag,norm_mul]
    exact (mul_le_mul_of_nonneg_left (upper x hx i j) (norm_nonneg (a i))).trans
      (le_of_eq (by change ‖(w i)⁻¹‖ * ‖w i‖ = 1; rw [← norm_mul,inv_mul_cancel₀ (ne i),norm_one]))
  · intro i
    obtain ⟨x,hx,j,eq⟩ := hit i
    refine ⟨D a x,⟨x,hx,rfl⟩,j,?_⟩
    rw [diag,norm_mul,eq]
    change ‖(w i)⁻¹‖ * ‖w i‖ = 1
    rw [← norm_mul,inv_mul_cancel₀ (ne i),norm_one]

end Q473Plus.Exact
