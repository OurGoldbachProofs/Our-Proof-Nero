import Mathlib

namespace Q484.Local
open MvPolynomial

private theorem disc_mul_vanish {σ R : Type*} [CommRing R]
    {p q : MvPolynomial σ R} {m n : ℕ}
    (hp : ∀ a : σ →₀ ℕ, a.degree < m → p.coeff a = 0)
    (hq : ∀ b : σ →₀ ℕ, b.degree < n → q.coeff b = 0)
    (d : σ →₀ ℕ) (hd : d.degree < m + n) : (p * q).coeff d = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have h : x.1.degree + x.2.degree < m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    exact hd
  by_cases ha : x.1.degree < m
  · rw [hp x.1 ha, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

private theorem disc_pow_vanish {σ R : Type*} [CommRing R]
    (p : MvPolynomial σ R) (hp : p.coeff 0 = 0) (m : ℕ) :
    ∀ d : σ →₀ ℕ, d.degree < m → (p ^ m).coeff d = 0 := by
  induction m with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    rw [pow_succ]
    apply disc_mul_vanish (n := 1) ih
    intro a ha
    have hz := (Finsupp.degree_eq_zero_iff a).mp (show a.degree = 0 by omega)
    rw [hz, hp]

variable {V F : Type*} [CommRing F] {l n : ℕ}
    (f : Fin l → MvPolynomial (Fin l ⊕ Fin n) (MvPolynomial V F)) (k : Fin l → ℕ)

noncomputable def discMonomial : MvPolynomial (Fin l ⊕ Fin n) (MvPolynomial V F) :=
  ∏ i, (f i) ^ k i

theorem discMonomial_coeff_zero (hf : ∀ i, (f i).coeff 0 = 0)
    (d : (Fin l ⊕ Fin n) →₀ ℕ) (hd : d.degree < ∑ i, k i) :
    (discMonomial f k).coeff d = 0 := by
  classical
  suffices ∀ s : Finset (Fin l), ∀ a : (Fin l ⊕ Fin n) →₀ ℕ,
      a.degree < ∑ i ∈ s, k i → (∏ i ∈ s, (f i) ^ k i).coeff a = 0 from
    this Finset.univ d hd
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact disc_mul_vanish (disc_pow_vanish (f i) (hf i) (k i)) ih

theorem discMonomial_map {R : Type*} [CommRing R] (φ : MvPolynomial V F →+* R) :
    MvPolynomial.map φ (discMonomial f k) = ∏ i, (MvPolynomial.map φ (f i)) ^ k i := by
  simp only [discMonomial, map_prod, map_pow]

end Q484.Local

