import Mathlib
namespace Q473Plus.Lie
variable {R M A I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup A] [Module R A] [Fintype I]

theorem change_lattice (p : R) (c n : ℕ) (b : Module.Basis I R M)
    (ρ σ : M →ₗ[R] A)
    (close : ∀ i, ∃ z : A, σ (b i) - ρ (b i) = p^(n+c) • z)
    (x : M) (X : A) (log : ρ x = p^c • X) :
    ∃ Y : A, σ x = p^c • Y ∧ ∃ z : A, Y-X = p^n • z := by
  choose z hz using close
  let u := ∑ i, b.repr x i • z i
  have diff : σ x - ρ x = p^(n+c) • u := by
    calc
      _ = (σ - ρ) (∑ i, b.repr x i • b i) := by rw [b.sum_repr]; rfl
      _ = ∑ i, b.repr x i • (σ (b i) - ρ (b i)) := by
        simp only [map_sum,map_smul,LinearMap.sub_apply]
      _ = _ := by
        unfold u
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hz,smul_comm]
  refine ⟨X + p^n • u,?_,u,by abel⟩
  rw [smul_add,← log,smul_smul,← pow_add,add_comm c n,← diff]
  abel

theorem small_shift (p : R) {n : ℕ} (hn : 2 ≤ n) (X Y : A)
    (hx : ∃ a : A, X = p^2 • a) (h : ∃ z : A, Y-X = p^n • z) :
    ∃ a : A, Y = p^2 • a := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,ha⟩ := hx
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨a + p^m • z,by rw [smul_add,← ha,smul_smul,← pow_add,← hz]; abel⟩
end Q473Plus.Lie
