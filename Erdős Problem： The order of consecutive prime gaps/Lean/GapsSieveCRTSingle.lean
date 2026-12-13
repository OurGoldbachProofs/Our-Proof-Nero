import GapsSieveCRTBVBound
import GapsSieveCRTMatch

import GapsSieveCRTFibres
import GapsSieveCRTResiduePrime

open Finset
open scoped Classical
namespace Gaps.Sieve
noncomputable section
variable {K N W b h : ℕ} {z : (Fin K → ℕ) × (Fin K → ℕ)}

def crtMain (H : Fin K → ℕ) (a : Option ℕ) (z : (Fin K → ℕ) × (Fin K → ℕ)) :=
  ∏ p ∈ (modulus z).primeFactors, crtLocal H a p (crtIndices z.1 p) (crtIndices z.2 p)

theorem crt_transfer_dec {N q : ℕ} (hq : 0 < q)
    (F : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] (C E : ℝ) (A : ℕ → Prop)
    (skip : ∀ r ∈ range q, ¬ A r → F r = 0)
    (estimate : ∀ r ∈ range q, A r →
      |(∑ n ∈ Ioc N (2*N), if P n ∧ n ≡ r [MOD q] then (1:ℝ) else 0) - C| ≤ E) :
    |(∑ n ∈ Ioc N (2*N), if P n then F (n%q) else 0) - C*(∑ r ∈ range q, F r)| ≤
      (∑ r ∈ range q, |F r|)*E := by
  have expand (n : ℕ) :
      (if P n then F (n%q) else 0) =
        ∑ r ∈ range q, (if P n ∧ n ≡ r [MOD q] then (1:ℝ) else 0)*F r := by
    rw [sum_eq_single_of_mem (n%q) (mem_range.mpr (Nat.mod_lt _ hq))]
    · have h : n ≡ n%q [MOD q] := (Nat.mod_modEq _ _).symm
      simp [h,ite_mul]
    · intro r hr ne
      have nmod : ¬ n ≡ r [MOD q] := by
        intro he
        exact ne ((Nat.mod_eq_of_lt (mem_range.mp hr)).symm.trans he.symm)
      simp [nmod]
  simp_rw [expand]
  rw [sum_comm,mul_sum,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r hr
  rw [← sum_mul,← sub_mul,abs_mul,mul_comm _ E]
  by_cases h : A r
  · exact mul_le_mul_of_nonneg_right (estimate r hr h) (abs_nonneg _)
  · simp [skip r hr h]
theorem crt_single (H : Fin K → ℕ) (a : Option ℕ) (hz : tupleFree z)
    (P : ℕ → Prop) [DecidablePred P] (C E : ℝ) (he : 0 ≤ E)
    (good : ∀ n ∈ Ioc N (2*N), P n → ∀ h ∈ a, (n%modulus z+h).Coprime (modulus z))
    (estimate : ∀ r ∈ range (modulus z), (∀ h ∈ a, (r+h).Coprime (modulus z)) →
      |(∑ n ∈ Ioc N (2*N), if P n ∧ n ≡ r [MOD modulus z] then (1:ℝ) else 0) -
        C/(if a.isSome then ((modulus z).totient:ℝ) else modulus z)| ≤ E) :
    |(∑ n ∈ Ioc N (2*N), if P n then crtFactor H z.1 n * crtFactor H z.2 n else 0) -
      C * crtMain H a z| ≤ (2:ℝ)^(modulus z).primeFactors.card * E := by
  have q := modulus_pos z
  have matchEq := crt_match H a z (q := modulus z)
  have eq (n : ℕ) := matchEq n (fun i => ⟨(hz i).1.ne_zero,(hz i).2.ne_zero⟩) q.ne'
    (fun _ hp i hd => (prime_dvd_modulus hz hp).mpr ⟨i,hd⟩)
  have vanish : ∀ r ∈ range (modulus z), ¬(∀ h ∈ a, (r+h).Coprime (modulus z)) →
      crtByResidue H a z (modulus z) r = 0 := by
    intro r hr bad
    have e := eq r
    rw [Nat.mod_eq_of_lt (mem_range.mp hr),if_neg bad] at e
    exact e
  have bound := crt_transfer_dec q _ P _ E _ vanish estimate
  have e : (∑ n ∈ Ioc N (2*N), if P n then crtByResidue H a z (modulus z) (n%modulus z) else 0) =
      ∑ n ∈ Ioc N (2*N), if P n then crtFactor H z.1 n * crtFactor H z.2 n else 0 := by
    apply sum_congr rfl
    intro n hn
    by_cases p : P n
    · rw [if_pos p,if_pos p,eq,if_pos (good n hn p)]
    · simp [p]
  rw [e] at bound
  unfold crtMain
  rw [← crt_by_residue_mean H a z q (modulus_squarefree z),← mul_div_assoc]
  rw [div_mul_eq_mul_div] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right
    (crt_by_residue_abs H a z q (modulus_squarefree z) (fun p hp =>
      (prime_dvd_modulus hz (Nat.mem_primeFactors.mp hp).1).mp
        (Nat.mem_primeFactors.mp hp).2.1)) he)

theorem crt_single_plain (H : Fin K → ℕ) (N b : ℕ) (hw : 0 < W) (hz : tupleFree z)
    (cop : ∀ i, (z.1 i).Coprime W ∧ (z.2 i).Coprime W) :
    |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then crtFactor H z.1 n * crtFactor H z.2 n else 0) -
      (N:ℝ)/W * crtMain H none z| ≤ (2:ℝ)^(modulus z).primeFactors.card := by
  suffices est : ∀ r ∈ range (modulus z), (∀ t ∈ (none : Option ℕ), (r+t).Coprime (modulus z)) →
      |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] ∧ n ≡ r [MOD modulus z] then (1:ℝ) else 0) -
      (N:ℝ)/W/(modulus z)| ≤ 1 by
    exact (crt_single H none hz (fun n => n ≡ b [MOD W]) ((N:ℝ)/W) 1 (by norm_num)
    (N := N) (by simp) est).trans (mul_one _).le
  intro r hr _
  simpa [div_div] using
    (crt_residue (N := N) (b := b) (r := r) hw (modulus_pos z) (modulus_coprime cop).symm)

theorem crt_single_prime (H : Fin K → ℕ) (hw : 0 < W) (hz : tupleFree z)
    (cop : ∀ i, (z.1 i).Coprime W ∧ (z.2 i).Coprime W)
    (hb : (b+h).Coprime W) (small : modulus z ≤ N) :
    |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] ∧ (n+h).Prime then
        crtFactor H z.1 n * crtFactor H z.2 n else 0) -
      ((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N)/W.totient * crtMain H (some h) z| ≤
      (2:ℝ)^(modulus z).primeFactors.card * (crtError N (W*modulus z) + 2*h) := by
  refine crt_single H (some h) hz (fun n => n ≡ b [MOD W] ∧ (n+h).Prime) (N := N)
    (((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N)/W.totient)
    (crtError N (W*modulus z) + 2*h) ?_ ?_ ?_
  · have nonneg : 0 ≤ crtError N (W*modulus z) := bv_raw_nonneg (Nat.mul_pos hw (modulus_pos z))
    positivity
  · intro n hn hp t ht
    have : t = h := (Option.some.inj ht).symm
    subst t
    exact crt_prime_active (modulus_pos z) small (mem_Ioc.mp hn).1 hp.2
  · intro r hr head
    have co := (modulus_coprime cop).symm
    simpa only [and_assoc,and_comm,and_left_comm,Nat.totient_mul co,Nat.cast_mul,
      Option.isSome_some,if_true,div_div] using
      (crt_residue_prime (N := N) hw (modulus_pos z) co hb (head h rfl))

#print axioms crt_single_plain
#print axioms crt_single_prime
end
end Gaps.Sieve
