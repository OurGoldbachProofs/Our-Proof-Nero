import Q473Plus.Lie.RankGrowth
namespace Q473Plus.Lie.Grid.Model

def fastConstant (theory : ∀ r, Decomposition r) (d a : ℕ) :=
  rankBound theory (d^2) * a * (1 + (2*d^2 + 12))

theorem fast_growth {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : ∀ r, Decomposition r) {d : ℕ} (rank : Module.finrank ℤ_[p] M ≤ d^2)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (φ : Fin d → M →ₗ[ℤ_[p]] ℤ_[p])
    (sk : ∀ u v, A u v = -A v u)
    (jac : ∀ u v w, A u (A v w) = A (A u v) w + A v (A u w))
    {a n h k : ℕ} (hn : 2 ≤ n)
    (det : ¬ ∀ j, ∀ y ∈ layer A ⊤ (d^2),
      (p : ℤ_[p])^(a*(n+(2*d^2+12))) ∣ φ j y)
    (deep : ∀ j, ∀ y ∈ layer A ⊤ h, (p : ℤ_[p])^k ∣ φ j y) :
    k ≤ fastConstant theory d a * n * 2^h := by
  push Not at det
  obtain ⟨j,y,hy,hnz⟩ := det
  have pos : 0 < a*(n+(2*d^2+12)) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at hnz
    exact hnz (one_dvd _)
  have aux := rank_growth theory rank A (φ j) sk jac (a*(n+(2*d^2+12))-1) h k
    ⟨y,hy,by rwa [Nat.sub_add_cancel pos]⟩ (deep j)
  rw [Nat.sub_add_cancel pos] at aux
  have le : n+(2*d^2+12) ≤ (1+(2*d^2+12))*n := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
  refine aux.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left a le)).trans ?_)
  unfold fastConstant
  exact le_of_eq (by ring)
end Q473Plus.Lie.Grid.Model
