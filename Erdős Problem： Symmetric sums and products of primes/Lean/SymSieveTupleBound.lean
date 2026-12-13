import SymSieveLarge
open Finset
namespace SymPrime.Sieve

theorem tuple_sift_of_interval
    (sift_interval : ∀ (P A : Finset ℕ) (N X D : ℕ),
      (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, (A.image (· % p)).card < p) →
      1 < D → (∑ p ∈ P, ((A.image (· % p)).card : ℝ) / p * Real.log p) ≤ Real.log D / 2 →
      (((Ioc N (N+X)).filter fun n => ∀ p ∈ P, ∀ a ∈ A, ¬ p ∣ n+a).card : ℝ) ≤
        2 * X * (∏ p ∈ P, (1 - ((A.image (· % p)).card : ℝ) / p)) + (D:ℝ)^8)
    {r : ℕ} (h : Fin r → ℕ) (hm : StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ))
    (N X z : ℕ) (hz : 2 ≤ z) (hzN : z ≤ N) :
    (((Ioc N (N+X)).filter fun n => ∀ i : Fin (r+1),
      Nat.Prime (n+(Fin.cons 0 h : Fin (r+1) → ℕ) i)).card : ℝ) ≤
      2 * X * (∏ p ∈ (z+1).primesBelow.filter (fun p => r+1 < p),
        (1 - (((univ.image (Fin.cons 0 h : Fin (r+1) → ℕ)).image (· % p)).card : ℝ) / p)) +
        ((z^(4*(r+1)):ℕ):ℝ)^8 := by
  let A := univ.image (Fin.cons 0 h : Fin (r+1) → ℕ)
  have hc : A.card = r+1 := shifted_card h hm
  have hd : 1 < z ^ (4*A.card) := one_lt_pow₀ (show 1 < z by omega) (by omega)
  have sift := sift_interval ((z+1).primesBelow.filter (fun p => A.card < p))
    A N X (z^(4*A.card))
    (fun _ hp => Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1)
    (fun _ hp => lt_of_le_of_lt card_image_le (mem_filter.mp hp).2)
    hd (log_occupied A z hz)
  have bound := (Nat.cast_le (α := ℝ)).mpr (card_le_card (large_prime_filter A N X z hzN))
  have result := bound.trans sift
  rw [hc] at result
  rw [shifted_filter]
  exact result
#print axioms tuple_sift_of_interval
end SymPrime.Sieve
