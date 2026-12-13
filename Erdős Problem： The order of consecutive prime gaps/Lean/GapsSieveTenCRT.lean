import GapsSieveTensor
import GapsSieveTenWeighted
import GapsSieveTenLocalCRT
import GapsSieveCRTFibres
open Finset
namespace Gaps.Sieve

theorem tensor_crt (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℕ, ∀ W X : ℕ, ∀ H : Fin K → ℕ, ∀ a : Option ℕ,
    (∀ p : ℕ, p.Prime → p ≤ X → p.Coprime W → w < p ∧
      Function.Injective (fun i => H i % p) ∧ ∀ x ∈ a, ∀ i, H i % p ≠ x % p) →
    ∀ (U : ℝ) (y : (Fin K → ℕ) → ℝ),
    (∀ d ∈ Fintype.piFinset (fun _ : Fin K => support W X), |y d| ≤ U) →
    |(∑ d ∈ Fintype.piFinset (fun _ : Fin K => support W X),
        ∑ e ∈ Fintype.piFinset (fun _ : Fin K => support W X), y d*y e*
          (∏ p ∈ (modulus (d,e)).primeFactors, crtLocal H a p (crtIndices d p) (crtIndices e p))) -
      ∑ d ∈ Fintype.piFinset (fun _ : Fin K => support W X), (y d)^2 * ∏ i, ((d i).totient:ℝ)⁻¹| ≤
      U^2*(ε*(mass W X)^K) := by
  obtain ⟨w,h⟩ := tensor_bound (ι := Fin K) he
  refine ⟨max 2 w,?_⟩
  intro W X H a good U y bound
  let P := (Icc 1 X).filter (fun p => Nat.Prime p ∧ p.Coprime W)
  have hp (p : ℕ) (m : p ∈ P) := good p (mem_filter.mp m).2.1
    (mem_Icc.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2.2
  have includeP (p : ℕ) (pr : p.Prime) (le : p ≤ X) (cp : p.Coprime W) : p ∈ P :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,le⟩,pr,cp⟩
  have estimate := h W X P (fun p m => ⟨(mem_filter.mp m).2.1, (max_lt_iff.mp (hp p m).1).2⟩)
    includeP (crtLocal H a) (fun p m => crtLocal_bound (max_lt_iff.mp (hp p m).1).1
      (hp p m).2.1 (hp p m).2.2)
  rw [Fintype.card_fin] at estimate
  have weighted := ten_weighted estimate bound
  apply le_trans _ weighted
  apply le_of_eq
  congr 2
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he'
  have dmem := fun i => mem_filter.mp (Fintype.mem_piFinset.mp hd i)
  have emem := fun i => mem_filter.mp (Fintype.mem_piFinset.mp he' i)
  have free : tupleFree (d,e) := fun i => ⟨(dmem i).2.1,(emem i).2.1⟩
  have sub : (modulus (d,e)).primeFactors ⊆ P := by
    intro p m
    have pr := Nat.prime_of_mem_primeFactors m
    obtain ⟨i,hdi|hei⟩ := (prime_dvd_modulus free pr).mp (Nat.dvd_of_mem_primeFactors m)
    · exact includeP _ pr ((Nat.le_of_dvd (mem_Icc.mp (dmem i).1).1 hdi).trans
        (mem_Icc.mp (dmem i).1).2) ((dmem i).2.2.coprime_dvd_left hdi)
    · exact includeP _ pr ((Nat.le_of_dvd (mem_Icc.mp (emem i).1).1 hei).trans
        (mem_Icc.mp (emem i).1).2) ((emem i).2.2.coprime_dvd_left hei)
  apply congrArg (fun v => y d * y e * v)
  apply prod_subset sub
  intro p mp hn
  have no : ¬ ∃ i, p ∣ d i ∨ p ∣ e i := fun hi =>
    hn ((mem_filter.mp mp).2.1.mem_primeFactors ((prime_dvd_modulus free
      (mem_filter.mp mp).2.1).mpr hi) (modulus_pos _).ne')
  have nd : crtIndices d p = ∅ := filter_eq_empty_iff.mpr (fun i _ h => no ⟨i,.inl h⟩)
  have ne : crtIndices e p = ∅ := filter_eq_empty_iff.mpr (fun i _ h => no ⟨i,.inr h⟩)
  rw [nd,ne]
  exact crtLocal_empty H a (max_lt_iff.mp (hp p mp).1).1

#print axioms tensor_crt
end Gaps.Sieve
