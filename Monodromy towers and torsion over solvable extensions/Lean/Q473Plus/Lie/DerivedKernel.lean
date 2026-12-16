import Q473Plus.Lie.Growth
namespace Q473Plus.Lie
variable {K L V : Type} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup V] [Module K V]

theorem ideal_layer (B : L →ₗ[K] L →ₗ[K] L)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (n : ℕ) (x y : L) (hy : y ∈ layer B ⊤ n) : B x y ∈ layer B ⊤ n := by
  induction n generalizing y with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer] at hy ⊢
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem y hy =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hy
      rw [jac]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_,ih a ha,_,hb,rfl⟩)
        (Submodule.subset_span ⟨_,ha,_,ih b hb,rfl⟩)

def kernelLayer (B : L →ₗ[K] L →ₗ[K] L) (ρ : L →ₗ[K] Module.End K V)
    (n : ℕ) : Submodule K V where
  carrier := {v | ∀ x ∈ layer B ⊤ n, ρ x v = 0}
  zero_mem' := by intro x _; simp
  add_mem' := by intro a b ha hb x hx; rw [map_add,ha x hx,hb x hx,add_zero]
  smul_mem' := by intro c a ha x hx; rw [map_smul,ha x hx,smul_zero]

theorem kernel_stable (B : L →ₗ[K] L →ₗ[K] L) (ρ : L →ₗ[K] Module.End K V)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (rep : ∀ x y, ρ (B x y) = ρ x * ρ y - ρ y * ρ x)
    (n : ℕ) (x : L) (v : V) (hv : v ∈ kernelLayer B ρ n) :
    ρ x v ∈ kernelLayer B ρ n := by
  intro y hy
  have h : ρ (B x y) v = 0 := hv _ (ideal_layer B jac n x y hy)
  rw [rep,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    show ρ y v = 0 from hv y hy,map_zero,zero_sub,neg_eq_zero] at h
  exact h
end Q473Plus.Lie
