import GapsBase
open Finset
namespace Gaps.Sieve

private theorem extend_primes {K A b : ℕ} {H : Fin K → ℕ}
    (hadm : Admissible H) (hb : ∀ i, Nat.Coprime (b + H i) A)
    (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    ∃ r, r ≡ b [MOD A] ∧ ∀ p ∈ S, ∀ i, ¬p ∣ r + H i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨b, Nat.ModEq.refl _, by simp⟩
  | @insert p S fresh ih =>
    have prime := hp p (mem_insert_self ..)
    have old : ∀ q ∈ S, Nat.Prime q := fun q h => hp q (mem_insert_of_mem h)
    obtain ⟨r,hr,avoid⟩ := ih old
    by_cases h : p ∣ A
    · refine ⟨r,hr,?_⟩
      intro q hq i
      rcases mem_insert.mp hq with rfl|hq
      · intro dvd
        exact Nat.not_coprime_of_dvd_of_dvd prime.one_lt
          (((hr.add_right (H i)).dvd_iff h).mp dvd) h (hb i)
      · exact avoid q hq i
    have co : p.Coprime (A * ∏ q ∈ S, q) := by
      refine Nat.Coprime.mul_right (prime.coprime_iff_not_dvd.mpr h) ?_
      exact Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes prime (old q hq)).mpr (by rintro rfl; contradiction)
    obtain ⟨a,ha⟩ := hadm p prime
    obtain ⟨z,hz,agree⟩ := Nat.chineseRemainder co a r
    refine ⟨z,(agree.of_dvd (dvd_mul_right A _)).trans hr,?_⟩
    intro q hq i hd
    rcases mem_insert.mp hq with rfl|hq
    · exact ha i (((hz.add_right (H i)).dvd_iff (dvd_refl _)).mp hd)
    · have dq := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x : ℕ => x) hq) A
      exact avoid q hq i (((agree.add_right (H i)).dvd_iff dq).mp hd)

theorem extend_class {K A W b : ℕ} {H : Fin K → ℕ}
    (_hA : 0 < A) (hW : 1 ≤ W) (hAW : A ∣ W)
    (hadm : Admissible H) (hb : ∀ i, Nat.Coprime (b + H i) A) :
    ∃ c < W, c % A = b % A ∧ ∀ i, Nat.Coprime (c + H i) W := by
  obtain ⟨r,eq,avoid⟩ := extend_primes hadm hb W.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h)
  have red := Nat.mod_modEq r W
  refine ⟨r % W,Nat.mod_lt _ hW,(red.of_dvd hAW).trans eq,?_⟩
  intro i
  apply Nat.coprime_of_dvd
  intro p prime hd hp
  exact avoid p (prime.mem_primeFactors hp (by omega)) i (((red.add_right (H i)).dvd_iff hp).mp hd)

#print axioms extend_class
end Gaps.Sieve
