import Q473Plus.Lie.FreeGrowth
namespace Q473Plus.Lie.Grid.Model

theorem descending {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (A : M →ₗ[R] M →ₗ[R] M) : Antitone (layer A ⊤) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact le_top
  | succ n ih =>
    change Submodule.span R {z | ∃ x ∈ layer A ⊤ (n+1), ∃ y ∈ layer A ⊤ (n+1), A x y = z} ≤
      Submodule.span R {z | ∃ x ∈ layer A ⊤ n, ∃ y ∈ layer A ⊤ n, A x y = z}
    apply Submodule.span_mono
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,ih hx,y,ih hy,rfl⟩

def rankBound (theory : ∀ r, Decomposition r) (N : ℕ) : ℕ :=
  (Finset.range (N+1)).sup (fun r => universalBound r (theory r))

theorem rank_growth {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : ∀ r, Decomposition r) {N : ℕ} (rank : Module.finrank ℤ_[p] M ≤ N)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (φ : M →ₗ[ℤ_[p]] ℤ_[p])
    (sk : ∀ u v, A u v = -A v u)
    (jac : ∀ u v w, A u (A v w) = A (A u v) w + A v (A u w))
    (t m k : ℕ)
    (det : ∃ y ∈ layer A ⊤ N, ¬ (p : ℤ_[p])^(t+1) ∣ φ y)
    (deep : ∀ y ∈ layer A ⊤ m, (p : ℤ_[p])^k ∣ φ y) :
    k ≤ rankBound theory N * 2^m * (t+1) := by
  obtain ⟨y,hy,hn⟩ := det
  have h := free_growth (theory _) A φ sk jac t m k ⟨y,descending A rank hy,hn⟩ deep
  have le : universalBound (Module.finrank ℤ_[p] M) (theory _) ≤ rankBound theory N :=
    Finset.le_sup (f := fun r => universalBound r (theory r))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le rank))
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le))
end Q473Plus.Lie.Grid.Model
