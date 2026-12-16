import Q484.Stopping.Detect

namespace Q484.Stopping

open MvPolynomial Filter

variable {σ K V ι : Type*} [Finite σ] [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [Fintype ι]

/-- L1240–1244. Write a polynomial family of operators as a finite sum
of scalar polynomials times constant operators. A separating functional
turns a failure of invariance into a scalar polynomial of the same degree bound. -/
theorem finite_integral_invariance_tests (D : MvPolynomial σ K) (hD : D ≠ 0)
    (d : ℕ) (p : ι → MvPolynomial σ K) (hp : ∀ i, (p i).totalDegree ≤ d)
    (T : ι → V →ₗ[K] V) :
    ∃ s : Finset (σ → ℤ),
      (∀ b ∈ s, eval (fun j => (b j : K)) D ≠ 0) ∧
      ∀ (W : Submodule K V) (v : V) (x : σ → K),
        (∑ i, eval x (p i) • T i v) ∉ W →
          ∃ b ∈ s, (∑ i, eval (fun j => (b j : K)) (p i) • T i v) ∉ W := by
  classical
  obtain ⟨s, hs, htest⟩ := finite_integral_tests D hD d
  refine ⟨s, hs, ?_⟩
  intro W v x hx
  obtain ⟨f, hfx, hW⟩ := Submodule.exists_le_ker_of_notMem hx
  let q : MvPolynomial σ K := ∑ i, f (T i v) • p i
  have hd : q.totalDegree ≤ d := by
    apply (mem_restrictTotalDegree _ _ _).mp
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).mpr (hp i))
  have he (y : σ → K) : eval y q = f (∑ i, eval y (p i) • T i v) := by
    change (aeval y : MvPolynomial σ K →ₐ[K] K) q = _
    unfold q
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_comm _ _
  by_contra! h
  have hq : q = 0 := by
    apply htest _ hd
    intro b hb
    rw [he]
    exact LinearMap.mem_ker.mp (hW (h b hb))
  apply hfx
  rw [← he, hq, map_zero]

/-- The same integral parameter witnesses failure for frequently many
members of a varying family of subspaces. -/
theorem frequently_fixed_invariance_test {α : Type*} (D : MvPolynomial σ K)
    (hD : D ≠ 0) (d : ℕ) (p : ι → MvPolynomial σ K)
    (hp : ∀ i, (p i).totalDegree ≤ d) (T : ι → V →ₗ[K] V)
    (l : Filter α) (W : α → Submodule K V)
    (h : ∃ᶠ n in l, ∃ v ∈ W n, ∃ x : σ → K, (∑ i, eval x (p i) • T i v) ∉ W n) :
    ∃ b : σ → ℤ, eval (fun j => (b j : K)) D ≠ 0 ∧
      ∃ᶠ n in l, ∃ v ∈ W n, (∑ i, eval (fun j => (b j : K)) (p i) • T i v) ∉ W n := by
  classical
  obtain ⟨s, hs, htest⟩ := finite_integral_invariance_tests D hD d p hp T
  have hf : ∃ᶠ n in l, ∃ b : ↥s, ∃ v ∈ W n,
      (∑ i, eval (fun j => (b.val j : K)) (p i) • T i v) ∉ W n := by
    apply h.mono
    rintro n ⟨v, hv, x, hx⟩
    obtain ⟨b, hb, hfail⟩ := htest (W n) v x hx
    exact ⟨⟨b, hb⟩, v, hv, hfail⟩
  obtain ⟨b, hb⟩ := Filter.frequently_exists.mp hf
  exact ⟨b.val, hs _ b.property, hb⟩

end Q484.Stopping
