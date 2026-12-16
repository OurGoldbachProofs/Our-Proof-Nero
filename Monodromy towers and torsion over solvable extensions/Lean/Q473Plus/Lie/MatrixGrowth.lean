import Q473Plus.Lie.FastGrowth
namespace Q473Plus.Lie.Grid.Model
open Matrix
variable {p d : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

noncomputable def actionRow (ρ : M →ₗ[ℤ_[p]] Matrix (Fin d) (Fin d) ℤ_[p])
    (v : Fin d → ℤ_[p]) (j : Fin d) : M →ₗ[ℤ_[p]] ℤ_[p] where
  toFun x := (ρ x *ᵥ v) j
  map_add' := by intros; simp [add_mulVec]
  map_smul' := by intros; simp [smul_mulVec]

theorem matrix_growth [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : ∀ r, Decomposition r) (rank : Module.finrank ℤ_[p] M ≤ d^2)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M)
    (ρ : M →ₗ[ℤ_[p]] Matrix (Fin d) (Fin d) ℤ_[p])
    (faithful : Function.Injective ρ)
    (comm : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin d → ℤ_[p]) {a n h k : ℕ} (hn : 2 ≤ n)
    (det : ¬ ∀ j, ∀ y ∈ layer A ⊤ (d^2),
      (p : ℤ_[p])^(a*(n+(2*d^2+12))) ∣ (ρ y *ᵥ v) j)
    (deep : ∀ j, ∀ y ∈ layer A ⊤ h, (p : ℤ_[p])^k ∣ (ρ y *ᵥ v) j) :
    k ≤ fastConstant theory d a * n * 2^h := by
  refine fast_growth theory rank A (actionRow ρ v) ?_ ?_ hn det deep
  · intro x y
    apply faithful
    rw [map_neg,comm,comm,neg_sub]
  · intro x y z
    apply faithful
    simp only [map_add,comm]
    noncomm_ring
end Q473Plus.Lie.Grid.Model
