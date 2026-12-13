import SymSieveOccupied

open Finset
namespace SymPrime.Sieve

theorem large_prime_filter (A : Finset ℕ) (N X z : ℕ) (hz : z ≤ N) :
    ((Ioc N (N+X)).filter fun n => ∀ a ∈ A, Nat.Prime (n+a)) ⊆
      ((Ioc N (N+X)).filter fun n =>
        ∀ p ∈ (z+1).primesBelow.filter (fun p => A.card < p), ∀ a ∈ A, ¬ p ∣ n+a) := by
  intro n hn
  obtain ⟨hn, prime⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn, ?_⟩
  intro p hp a ha dvd
  obtain ⟨hp', pp⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
  have hlt := (mem_Ioc.mp hn).1
  have eq := (Nat.prime_dvd_prime_iff_eq pp (prime a ha)).mp dvd
  omega

theorem shifted_card {r : ℕ} (h : Fin r → ℕ)
    (hm : StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ)) :
    (univ.image (Fin.cons 0 h : Fin (r+1) → ℕ)).card = r+1 := by
  rw [card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]

theorem shifted_filter {r : ℕ} (h : Fin r → ℕ) (N X : ℕ) :
    ((Ioc N (N+X)).filter fun n => ∀ i : Fin (r+1),
      Nat.Prime (n+(Fin.cons 0 h : Fin (r+1) → ℕ) i)) =
      ((Ioc N (N+X)).filter fun n => ∀ a ∈ univ.image (Fin.cons 0 h : Fin (r+1) → ℕ),
        Nat.Prime (n+a)) := by
  ext n
  simp

#print axioms large_prime_filter
end SymPrime.Sieve
