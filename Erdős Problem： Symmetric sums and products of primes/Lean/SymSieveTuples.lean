import SymSieveScaledTuple
import SymSieveScale
import GapsOverlapSieve

open Finset Filter
namespace SymPrime.Sieve

theorem tuple_sift {r : ℕ} (h : Fin r → ℕ) (hm : StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ))
    (N X z : ℕ) (hz : 2 ≤ z) (hzN : z ≤ N) :
    (((Ioc N (N+X)).filter fun n => ∀ i : Fin (r+1),
      Nat.Prime (n+(Fin.cons 0 h : Fin (r+1) → ℕ) i)).card : ℝ) ≤
      2 * X * (∏ p ∈ (z+1).primesBelow.filter (fun p => r+1 < p),
        (1 - (((univ.image (Fin.cons 0 h : Fin (r+1) → ℕ)).image (· % p)).card : ℝ) / p)) +
        ((z^(4*(r+1)):ℕ):ℝ)^8 :=
  tuple_sift_of_interval Gaps.Overlap.sift_interval h hm N X z hz hzN

theorem tuple_bound (r : ℕ) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ h : Fin r → ℕ,
      StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ) →
      ∀ N X z : ℕ, 2 ≤ z → z ≤ N →
      (((Ioc N (N+X)).filter fun n => ∀ i : Fin (r+1),
        Nat.Prime (n+(Fin.cons 0 h : Fin (r+1) → ℕ) i)).card : ℝ) ≤
        K * X * (1 / Real.log z)^(r+1) * boxWeight C h + (z:ℝ)^(32*(r+1)) :=
  tuple_bound_of_interval Gaps.Overlap.sift_interval r

theorem scaled_tuple (r : ℕ) (hr : 1 ≤ r) :
    ∃ K C : ℝ, 0<K ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop, ∃ X : ℕ, p (2*N) ≤ N+X ∧
      ∀ h : Fin r → ℕ, StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ) →
      (((Ioc N (N+X)).filter fun n => ∀ i : Fin (r+1),
        Nat.Prime (n+(Fin.cons 0 h : Fin (r+1) → ℕ) i)).card : ℝ) ≤
        K * N / (Real.log N)^r * boxWeight C h :=
  scaled_tuple_of_interval Gaps.Overlap.sift_interval r (scale r hr)

#print axioms tuple_sift
#print axioms tuple_bound
#print axioms scaled_tuple
end SymPrime.Sieve
