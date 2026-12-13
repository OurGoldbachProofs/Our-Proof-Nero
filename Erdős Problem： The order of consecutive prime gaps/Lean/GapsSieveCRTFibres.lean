import Mathlib
open Finset
namespace Gaps.Sieve
variable {K : ℕ}

def tupleFree (z : (Fin K → ℕ) × (Fin K → ℕ)) :=
  ∀ i, Squarefree (z.1 i) ∧ Squarefree (z.2 i)

def modulus (z : (Fin K → ℕ) × (Fin K → ℕ)) : ℕ :=
  ∏ p ∈ (∏ i, z.1 i * z.2 i).primeFactors, p

theorem modulus_squarefree (z : (Fin K → ℕ) × (Fin K → ℕ)) :
    Squarefree (modulus z) := Nat.squarefree_prod_primeFactors _

theorem modulus_pos (z : (Fin K → ℕ) × (Fin K → ℕ)) :
    0 < modulus z := Nat.pos_of_ne_zero (modulus_squarefree z).ne_zero

theorem modulus_dvd (z : (Fin K → ℕ) × (Fin K → ℕ)) :
    modulus z ∣ ∏ i, z.1 i * z.2 i := Nat.prod_primeFactors_dvd _

variable {z : (Fin K → ℕ) × (Fin K → ℕ)} {W p : ℕ}

theorem prime_dvd_modulus (hz : tupleFree z) (hp : p.Prime) :
    p ∣ modulus z ↔ ∃ i, p ∣ z.1 i ∨ p ∣ z.2 i := by
  have nonzero : ∏ i, z.1 i * z.2 i ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hz i).1.ne_zero (hz i).2.ne_zero
  have eq : (modulus z).primeFactors = (∏ i, z.1 i * z.2 i).primeFactors :=
    Nat.primeFactors_prod_primeFactors _
  have h := Finset.ext_iff.mp eq p
  simpa [Nat.mem_primeFactors, hp, (modulus_pos z).ne', nonzero,
    hp.prime.dvd_finsetProd_iff, hp.dvd_mul] using h

theorem modulus_coprime (hz : ∀ i, (z.1 i).Coprime W ∧ (z.2 i).Coprime W) :
    (modulus z).Coprime W :=
  Nat.Coprime.of_dvd_left (modulus_dvd z)
    (Nat.coprime_prod_left_iff.mpr fun i _ => Nat.coprime_mul_iff_left.mpr (hz i))

private theorem recover {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (h : a.primeFactors = b.primeFactors) : a = b :=
  (Nat.prod_primeFactors_of_squarefree ha).symm.trans
    (by rw [h, Nat.prod_primeFactors_of_squarefree hb])

theorem modulus_fibre (D : Finset ((Fin K → ℕ) × (Fin K → ℕ)))
    (hf : ∀ z ∈ D, tupleFree z) (q : ℕ) :
    (D.filter fun z => modulus z = q).card ≤ (2^(2*K))^q.primeFactors.card := by
  let F := D.filter fun z => modulus z = q
  have good (a : F) : tupleFree a.val := hf _ (mem_filter.mp a.property).1
  have incl (a : F) (i : Fin K) :
      (a.val.1 i).primeFactors ⊆ q.primeFactors ∧ (a.val.2 i).primeFactors ⊆ q.primeFactors := by
    rw [← (mem_filter.mp a.property).2]
    constructor
    · intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      exact pp.mem_primeFactors ((prime_dvd_modulus (good a) pp).mpr
        ⟨i,Or.inl (Nat.dvd_of_mem_primeFactors hp)⟩) (modulus_pos _).ne'
    · intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      exact pp.mem_primeFactors ((prime_dvd_modulus (good a) pp).mpr
        ⟨i,Or.inr (Nat.dvd_of_mem_primeFactors hp)⟩) (modulus_pos _).ne'
  let enc : F → Fin K → ↥q.primeFactors.powerset × ↥q.primeFactors.powerset :=
    fun a i => (⟨_,mem_powerset.mpr (incl a i).1⟩,⟨_,mem_powerset.mpr (incl a i).2⟩)
  have inj : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact recover (good a i).1 (good b i).1 (congrArg (fun x => x.1.val) (congrFun h i))
    · funext i
      exact recover (good a i).2 (good b i).2 (congrArg (fun x => x.2.val) (congrFun h i))
  have bound := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe,
    card_powerset, Fintype.card_fin, ← pow_add, ← pow_mul] at bound
  rw [← pow_mul, show 2*K*q.primeFactors.card =
    (q.primeFactors.card + q.primeFactors.card)*K by ring]
  exact bound

theorem modulus_weighted (D : Finset ((Fin K → ℕ) × (Fin K → ℕ)))
    (hf : ∀ z ∈ D, tupleFree z) (X : ℕ) (hx : ∀ z ∈ D, modulus z ≤ X)
    (f : ℕ → ℝ) (hn : ∀ q ∈ Icc 1 X, 0 ≤ f q) :
    ∑ z ∈ D, (2:ℝ)^(modulus z).primeFactors.card * f (modulus z) ≤
    ∑ q ∈ Icc 1 X, ((2^(2*K+1):ℕ):ℝ)^q.primeFactors.card * f q := by
  have cover : ∀ z ∈ D, modulus z ∈ Icc 1 X :=
    fun z hz => mem_Icc.mpr ⟨modulus_pos z,hx z hz⟩
  rw [← sum_fiberwise_of_maps_to' cover (fun q => (2:ℝ)^q.primeFactors.card * f q)]
  apply sum_le_sum
  intro q hq
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hn q hq)
  rw [pow_succ, Nat.cast_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast modulus_fibre D hf q
#print axioms modulus_weighted
end Gaps.Sieve
