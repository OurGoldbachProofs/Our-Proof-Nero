import GapsSieveCRTProduct
import GapsSieveCRTAbs
import GapsSieveCRTExpand
open Finset
open scoped Classical
namespace Gaps.Sieve
noncomputable section
variable {K : ℕ}

def crtByResidue (H : Fin K → ℕ) (a : Option ℕ)
    (z : (Fin K → ℕ) × (Fin K → ℕ)) (q n : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, crtProd H a z p (n%p)

theorem crt_match {q : ℕ} (H : Fin K → ℕ) (a : Option ℕ)
    (z : (Fin K → ℕ) × (Fin K → ℕ)) (n : ℕ)
    (nz : ∀ i, z.1 i ≠ 0 ∧ z.2 i ≠ 0) (hq : q ≠ 0)
    (sub : ∀ p, p.Prime → ∀ i, p ∣ z.1 i ∨ p ∣ z.2 i → p ∣ q) :
    crtByResidue H a z q (n%q) =
      if (∀ h ∈ a, (n%q+h).Coprime q) then crtFactor H z.1 n * crtFactor H z.2 n else 0 := by
  unfold crtByResidue
  split
  · next h =>
      have hh := (crt_active_iff hq a n).mpr h
      rw [← crt_expand H z.1 n (fun i => (nz i).1) hq (fun p hp i hd => sub p hp i (.inl hd)),
          ← crt_expand H z.2 n (fun i => (nz i).2) hq (fun p hp i hd => sub p hp i (.inr hd)),
          ← prod_mul_distrib]
      exact prod_congr rfl fun p hp => if_pos (hh p hp)
  · next h =>
      have hn := mt (crt_active_iff hq a n).mp h
      push Not at hn
      obtain ⟨p,hp,t,ht,hdiv⟩ := hn
      apply prod_eq_zero hp
      exact if_neg fun e => e t ht hdiv

theorem crt_prime_active {q N n h : ℕ} (pos : 0 < q) (hq : q ≤ N) (hn : N < n)
    (prime : (n+h).Prime) : (n%q+h).Coprime q := by
  have hcop : (n+h).Coprime q := prime.coprime_iff_not_dvd.mpr
    (fun d => by
      have := Nat.le_of_dvd pos d
      omega)
  unfold Nat.Coprime
  rw [((Nat.mod_modEq n q).add_right h).gcd_eq]
  exact hcop
#print axioms crt_match
end
end Gaps.Sieve
open Finset
open scoped Classical
namespace Gaps.Sieve
noncomputable section
variable {K : ℕ}

theorem crt_by_residue_abs {q : ℕ} (H : Fin K → ℕ) (a : Option ℕ)
    (z : (Fin K → ℕ) × (Fin K → ℕ))
    (hq : 0 < q) (sq : Squarefree q)
    (active : ∀ p ∈ q.primeFactors, ∃ i, p ∣ z.1 i ∨ p ∣ z.2 i) :
    (∑ r ∈ range q, |crtByResidue H a z q r|) ≤ (2:ℝ)^q.primeFactors.card := by
  simp only [crtByResidue, abs_prod]
  rw [sum_prod_primeFactors hq sq (fun p x => |crtProd H a z p x|)]
  have bound : ∀ p ∈ q.primeFactors, ∑ x ∈ range p, |crtProd H a z p x| ≤ 2 := by
    intro p hp
    obtain ⟨i,hi⟩ := active p hp
    have prime := (Nat.mem_primeFactors.mp hp).1
    exact (sum_le_sum (fun x _ => crtProd_le prime H a z i hi x)).trans (sum_crtEntry prime _)
  clear active
  generalize q.primeFactors = s at bound ⊢
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, card_insert_of_notMem hp,pow_succ']
    exact mul_le_mul (bound p (mem_insert_self p s))
      (ih (fun t ht => bound t (mem_insert_of_mem ht)))
      (by positivity) (by norm_num)

theorem crt_by_residue_mean {q : ℕ} (H : Fin K → ℕ) (a : Option ℕ)
    (z : (Fin K → ℕ) × (Fin K → ℕ)) (hq : 0 < q) (sq : Squarefree q) :
    (∑ r ∈ range q, crtByResidue H a z q r) / (if a.isSome then (q.totient:ℝ) else q) =
    ∏ p ∈ q.primeFactors, crtLocal H a p (crtIndices z.1 p) (crtIndices z.2 p) := by
  unfold crtByResidue
  rw [sum_prod_primeFactors hq sq (crtProd H a z),← prod_primeFactors_denominator sq a,
    ← prod_div_distrib]
  rfl

#print axioms crt_by_residue_abs
#print axioms crt_by_residue_mean
end
end Gaps.Sieve
