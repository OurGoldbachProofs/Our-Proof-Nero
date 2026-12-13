import SymSieveTupleBound
import SymSieveLocal
open Finset
namespace SymPrime.Sieve

theorem tuple_bound_of_interval
    (sift_interval : ∀ (P A : Finset ℕ) (N X D : ℕ),
      (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, (A.image (· % p)).card < p) →
      1 < D → (∑ p ∈ P, ((A.image (· % p)).card : ℝ) / p * Real.log p) ≤ Real.log D / 2 →
      (((Ioc N (N+X)).filter fun n => ∀ p ∈ P, ∀ a ∈ A, ¬ p ∣ n+a).card : ℝ) ≤
        2 * X * (∏ p ∈ P, (1 - ((A.image (· % p)).card : ℝ) / p)) + (D:ℝ)^8)
    (r : ℕ) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ h : Fin r → ℕ,
      StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ) →
      ∀ N X z : ℕ, 2 ≤ z → z ≤ N →
      (((Ioc N (N+X)).filter fun n => ∀ i : Fin (r+1),
        Nat.Prime (n+(Fin.cons 0 h : Fin (r+1) → ℕ) i)).card : ℝ) ≤
        K * X * (1 / Real.log z)^(r+1) * boxWeight C h + (z:ℝ)^(32*(r+1)) := by
  obtain ⟨K,C,hK,hC,upper⟩ := local_product r
  refine ⟨2*K,C,by positivity,hC,?_⟩
  intro h hm N X z hz hzN
  apply (tuple_sift_of_interval sift_interval h hm N X z hz hzN).trans
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (upper h hm z hz) (by positivity : (0:ℝ) ≤ 2*X)).trans_eq ?_
    ring
  · rw [Nat.cast_pow, ← pow_mul, show 4 * (r + 1) * 8 = 32 * (r + 1) by ring]

#print axioms tuple_bound_of_interval
end SymPrime.Sieve
