import Mathlib

namespace Q484.Scales

def primeInts (P : Finset ℕ) : Finset ℤ := P.image (fun p : ℕ => (p : ℤ))

private theorem cast_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    IsCoprime (p : ℤ) (q : ℤ) := by
  have hg := Nat.gcd_eq_gcd_ab p q
  rw [((Nat.coprime_primes hp hq).mpr hne).gcd_eq_one, Nat.cast_one] at hg
  exact ⟨Nat.gcdA p q, Nat.gcdB p q, by rw [mul_comm, mul_comm (Nat.gcdB p q)]; exact hg.symm⟩

theorem primeInts_spec {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    ((∏ p ∈ P, p : ℕ) : ℤ) = (∏ l ∈ primeInts P, l) ∧
    (∀ l ∈ primeInts P, 0 < l) ∧
    Set.Pairwise (↑(primeInts P) : Set ℤ) (fun a b => IsCoprime a b) ∧
    ∀ q : ℕ, q.Prime → (∀ l ∈ P, l < q) → ∀ l ∈ primeInts P, IsCoprime l (q : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold primeInts
    rw [Finset.prod_image (by
      intro a _ b _ he
      exact Nat.cast_injective (R := ℤ) he), Nat.cast_prod]
  · intro l hl
    obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hl
    exact Nat.cast_pos.mpr (hp p h).pos
  · intro l hl m hm hne
    obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
    exact cast_primes (hp p h) (hp q hq) (fun he => hne (congrArg Nat.cast he))
  · intro q hq hlt l hl
    obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hl
    exact cast_primes (hp p h) hq (hlt p h).ne

end Q484.Scales
