import GapsSieveBase
import GapsSieveCRTProduct
open Finset
namespace Gaps.Sieve
noncomputable section

theorem crtEntry_prime {a n h : ℕ} (hsf : Squarefree a) (ha : a < n)
    (hp : Nat.Prime (n+h)) :
    (∏ p ∈ a.primeFactors, crtEntry p h n) = (a.totient:ℝ)⁻¹ := by
  have ht := prod_primeFactors_denominator hsf (some h)
  simp only [Option.isSome_some, ite_true] at ht
  rw [← ht, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hpa
  have hlt := Nat.le_of_dvd (Nat.pos_of_ne_zero hsf.ne_zero)
    (Nat.dvd_of_mem_primeFactors hpa)
  have hne : ¬ p ∣ n+h := by
    intro hd
    have eq := (Nat.dvd_prime hp).mp hd
    have hp2 := (Nat.prime_of_mem_primeFactors hpa).two_le
    omega
  simp [crtEntry, hne]

variable {k : ℕ}
theorem sum_insert (s : Finset ℕ) (i : Fin (k+1)) (f : (Fin (k+1) → ℕ) → ℝ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin (k+1) => s), f d =
    ∑ e ∈ Fintype.piFinset (fun _ : Fin k => s), ∑ a ∈ s, f (i.insertNth a e) := by
  rw [← sum_product']
  refine sum_bij (fun d _ => (i.removeNth d, d i)) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
      Fintype.mem_piFinset.mp hd (i.succAbove j), Fintype.mem_piFinset.mp hd i⟩
  · intro d _ e _ he
    have h := congrArg (fun t : (Fin k → ℕ) × ℕ => (i.insertNth t.2 t.1 : Fin (k+1) → ℕ)) he
    simpa only [Fin.insertNth_self_removeNth] using h
  · rintro ⟨e,a⟩ h
    obtain ⟨he,ha⟩ := mem_product.mp h
    refine ⟨i.insertNth a e,Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro j
      refine Fin.succAboveCases i ?_ ?_ j
      · simpa using ha
      · intro l
        simpa using Fintype.mem_piFinset.mp he l
    · simp [Fin.removeNth_insertNth]
  · intro d _
    simp only [Fin.insertNth_self_removeNth]

theorem crtFactor_prime_insert (H : Fin (k+1) → ℕ) (i : Fin (k+1)) (n a : ℕ)
    (d : Fin k → ℕ) (hsf : Squarefree a) (ha : a < n) (hp : Nat.Prime (n + H i)) :
    crtFactor H (i.insertNth a d) n = (a.totient:ℝ)⁻¹ * crtFactor (H ∘ i.succAbove) d n := by
  unfold crtFactor
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
    crtEntry_prime hsf ha hp,Function.comp_apply]

def singleY (k W N : ℕ) (i : Fin (k+1)) (d : Fin k → ℕ) : ℝ :=
  ∑ a ∈ support W N, y N (i.insertNth a d) * (a.totient:ℝ)⁻¹

theorem single_fold (W N : ℕ) (H : Fin (k+1) → ℕ) (i : Fin (k+1)) {n : ℕ}
    (hn : N < n) (hp : Nat.Prime (n+H i)) :
    poly W N H (y N) n = poly W N (H ∘ i.succAbove) (singleY k W N i) n := by
  unfold poly box
  rw [sum_insert _ i]
  apply sum_congr rfl
  intro e _
  rw [singleY, sum_mul]
  apply sum_congr rfl
  intro a ha
  obtain ⟨ha,hs,_⟩ := mem_filter.mp ha
  rw [crtFactor_prime_insert H i n a e hs (lt_of_le_of_lt (mem_Icc.mp ha).2 hn) hp,mul_assoc]
#print axioms single_fold
end
end Gaps.Sieve
