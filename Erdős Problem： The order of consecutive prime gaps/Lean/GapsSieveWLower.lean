import GapsMeanLower
import GapsBase
open Finset
namespace Gaps.Sieve

theorem allowed_of_prod (K : ℕ)
    (allowed_prod : ∀ {W : ℕ}, 0 < W → ∀ H : Fin K → ℕ, (((Finset.range W).filter (fun b => ∀ i, Nat.Coprime (b+H i) W)).card : ℝ) = W * ∏ p ∈ W.primeFactors, ((((Finset.range p).filter (fun b => ∀ i, ¬ p ∣ b+H i)).card : ℝ)/p))
    (allowed_prime : ∀ {p : ℕ}, p.Prime → ∀ H : Fin K → ℕ, ((Finset.range p).filter (fun b => ∀ i, ¬ p ∣ b+H i)).card + ((Finset.univ.image H).image (·%p)).card = p)
    (adm_lt : ∀ {p : ℕ}, p.Prime → ∀ {H : Fin K → ℕ}, Admissible H → ((Finset.univ.image H).image (·%p)).card < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : ℕ, 0 < W → ∀ H : Fin K → ℕ, StrictMono H → Admissible H →
      c * W * ((W.totient:ℝ)/W)^K ≤ (((Finset.range W).filter (fun b => ∀ i, Nat.Coprime (b+H i) W)).card : ℝ) := by
  obtain ⟨c,hc,lower⟩ := singular_lower K
  refine ⟨c,hc,?_⟩
  intro W hw H hm ha
  have he : (W.totient:ℝ) / W = ∏ p ∈ W.primeFactors, (1 - 1/(p:ℝ)) := by
    simpa [div_eq_iff (Nat.cast_ne_zero.mpr hw.ne' : (W : ℝ) ≠ 0), mul_comm]
      using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors W)
  have card : (univ.image H).card = K := by rw [card_image_of_injective _ hm.injective]; simp
  have lo := lower W.primeFactors (univ.image H) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    card (fun _ hp => adm_lt (Nat.prime_of_mem_primeFactors hp) ha)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo
    (Nat.cast_nonneg W)) (pow_nonneg (div_nonneg (Nat.cast_nonneg W.totient) (Nat.cast_nonneg W)) K))
  rw [allowed_prod hw H, mul_comm _ (W:ℝ), mul_assoc, he, singular, card, ← prod_pow, ← prod_mul_distrib]
  apply le_of_eq
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have pr := Nat.prime_of_mem_primeFactors hp
  have nonzero : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr pr.ne_zero
  have nz : 1 - 1/(p:ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one (by positivity : 0 < (p:ℝ))).mpr (by exact_mod_cast pr.one_lt)))
  rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero K nz),mul_one]
  have count := congrArg (Nat.cast : ℕ → ℝ) (allowed_prime pr H)
  rw [Nat.cast_add] at count
  field_simp
  linarith
#print axioms allowed_of_prod
end Gaps.Sieve
