import Mathlib

/-! The linear algebra in Q484_Heights_Frobenius.tex, lines 1303–1325.
The torsion Galois realization of these transformations is a separate step. -/
namespace Q484.Criterion

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def shear (u : V) : (K × V × W) ≃ₗ[K] (K × V × W) where
  toFun p := (p.1, p.2.1 + p.1 • u, p.2.2)
  invFun p := (p.1, p.2.1 - p.1 • u, p.2.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  map_add' := by
    intro p q
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change p.2.1 + q.2.1 + (p.1 + q.1) • u =
      (p.2.1 + p.1 • u) + (q.2.1 + q.1 • u)
    rw [add_smul, add_add_add_comm p.2.1 q.2.1]
  map_smul' := by
    intro a p
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change a • p.2.1 + (a * p.1) • u = a • (p.2.1 + p.1 • u)
    rw [smul_add, mul_smul]

theorem shear_apply (u : V) (x : K) (v : V) (S : W) :
    shear u (x, v, S) = (x, v + x • u, S) := rfl

theorem shear_add_apply (u t : V) (p : K × V × W) :
    shear (u + t) p = shear u (shear t p) := by
  obtain ⟨x, v, S⟩ := p
  rw [shear_apply, shear_apply, shear_apply, smul_add, add_assoc,
    add_comm (x • u) (x • t)]

theorem shear_orbit (U : V →ₗ[K] V) (τ : K) (hτ : τ ≠ 0) (b z : V) (S : W) :
    shear (τ⁻¹ • U (b - z)) (τ, -(U b), S) = (τ, -(U z), S) := by
  rw [shear_apply, smul_smul, mul_inv_cancel₀ hτ, one_smul, map_sub,
    sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]

theorem shear_projective_rigidity (U : V →ₗ[K] V) (hU : Function.Injective U)
    (τ : K) (hτ : τ ≠ 0) (z z' : V) (S : W) (a : K)
    (h : a • (τ, -(U z), S) = (τ, -(U z'), S)) : a = 1 ∧ z = z' := by
  have ha : a * τ = τ := congrArg Prod.fst h
  have he : a = 1 := mul_right_cancel₀ hτ (ha.trans (one_mul τ).symm)
  refine ⟨he, hU (neg_injective ?_)⟩
  rw [he, one_smul] at h
  exact congrArg (fun p : K × V × W => p.2.1) h

theorem shear_projective_nonconstant [Nontrivial V] (U : V →ₗ[K] V)
    (hU : Function.Injective U) (τ : K) (hτ : τ ≠ 0) (b : V) (S : W) :
    ∃ z : V, ∀ a : K, a • (τ, -(U b), S) ≠
      shear (τ⁻¹ • U (b - z)) (τ, -(U b), S) := by
  obtain ⟨z, hz⟩ := exists_ne b
  refine ⟨z, fun a h => ?_⟩
  rw [shear_orbit U τ hτ] at h
  exact hz (shear_projective_rigidity U hU τ hτ b z S a h).2.symm

end Q484.Criterion
