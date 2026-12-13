import GapsSieveRough
import GapsSieveNormalize
import GapsClassAPI
open Finset Filter
open scoped Classical
namespace Gaps.Sieve
variable {K W N m b w : ℕ} {H : Fin K → ℕ} {C c : ℝ}

theorem Good.lower (h : Good w W N H) {u : ℕ} (hu : u ≤ w) : Good u W N H :=
  ⟨h.pos,fun p hp hw => h.small p hp (hw.trans hu),h.inj,h.bound⟩

theorem sieve_combine (hm : 0 < m) (mk : m ≤ K) (hN : 0 < N) (hw : 0 < W)
    (hv : VarEstimates K N W) (hc : 0 < C)
    (mass : 0.98 * (N/(W:ℝ)) * varD W N K ^ K ≤
      ∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then raw W N H n else 0)
    (upper : (∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then raw W N H n else 0)
      ≤ 1.01 * (N/(W:ℝ)) * varD W N K ^ K)
    (sing : ∀ i, 2.7*((m:ℝ)/K)*(N/(W:ℝ))*varD W N K^K ≤
      ∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] ∧ (n+H i).Prime then raw W N H n else 0)
    (pair : ∀ i j, i ≠ j → (∑ n ∈ Ioc N (2*N),
      if n ≡ b [MOD W] ∧ (n+H i).Prime ∧ (n+H j).Prime then raw W N H n else 0)
      ≤ N/(W:ℝ) * (230*((m:ℝ)/K)^2 * varD W N K ^ K))
    (loss : (∑ n ∈ Ioc N (2*N), if (∃ i : Fin K, ∃ p : ℕ, p.Prime ∧ p ≤ ⌊(N:ℝ)^c⌋₊ ∧ p ∣ n + H i)
      then (if n ≡ b [MOD W] then raw W N H n else 0) else 0) ≤
      (0.01*((m:ℝ)/K)/(2*varA K)^K) * ((N:ℝ)/W * varB W N ^K))
    (bound : ∀ n ∈ Ioc N (2*N), (∀ i : Fin K, ∀ p : ℕ, p.Prime → p ≤ ⌊(N:ℝ)^c⌋₊ → ¬p∣n+H i) →
      |poly W N H (y N) n| ≤ C*(varB W N)^K) :
    ∃ μ, Moments m N H μ ∧ ∀ n ∈ Ioc N (2*N),
      μ n ≤ (2*C^2*(2*varA K)^K) * W * varB W N ^ K / N ∧
      (0 < μ n → n ≡ b [MOD W] ∧ ∀ i p, Nat.Prime p → p ≤ ⌊(N:ℝ)^c⌋₊ → ¬ p ∣ n+H i) := by
  let g := fun n => if n ≡ b [MOD W] then raw W N H n else 0
  let B : Set ℕ := {n | ∃ i : Fin K, ∃ p : ℕ, p.Prime ∧ p ≤ ⌊(N:ℝ)^c⌋₊ ∧ p ∣ n + H i}
  have ha := hv.posA
  have hd := hv.posD
  have hb := hv.posB
  have hpow : varB W N ^K ≤ (2*varA K)^K * varD W N K ^K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hb.le (by linarith [hv.lower]) _
  have bad : (∑ n ∈ (Ioc N (2*N)).filter (· ∈ B), g n) ≤
      0.01*((m:ℝ)/K)*(N/(W:ℝ) * varD W N K ^K) := by
    rw [sum_filter]
    refine le_trans loss ?_
    have hk : 0 < K := hm.trans_le mk
    calc
      _ ≤ (0.01*((m:ℝ)/K)/(2*varA K)^K) * ((N:ℝ)/W * ((2*varA K)^K * varD W N K ^K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = _ := by field_simp
  have gg : ∀ n, 0 ≤ g n := by intro n; unfold g raw; split <;> positivity
  obtain ⟨μ,mom,supp,ub⟩ := normalize_good (H := H) (N := N) (B := B) (S := N/(W:ℝ) * varD W N K ^K) hm mk (by positivity) gg
    (by simpa only [g,mul_assoc] using mass)
    (by simpa only [g,mul_assoc] using upper)
    (fun i => by
      rw [← mul_assoc]
      apply (sing i).trans_eq
      apply sum_congr rfl
      intro n _
      by_cases h : n ≡ b [MOD W] <;> simp [g,h])
    (fun i j ne => by
      apply le_trans _ (le_trans (pair i j ne) (le_of_eq (by ring)))
      apply le_of_eq
      apply sum_congr rfl
      intro n _
      by_cases h : n ≡ b [MOD W] <;> simp [g,h]) (by convert bad using 1; congr 1; ext x; simp)
  refine ⟨μ,mom,?_⟩
  intro n hn
  by_cases h : 0 < μ n
  · obtain ⟨out,good⟩ := supp n h
    have eq : n ≡ b [MOD W] := by by_contra ne; simp [g,ne] at good
    have rough : ∀ i p, Nat.Prime p → p ≤ ⌊(N:ℝ)^c⌋₊ → ¬ p ∣ n+H i :=
      fun i p hp le hdiv => out ⟨i,p,hp,le,hdiv⟩
    refine ⟨(ub n).trans ?_,fun _ => ⟨eq,rough⟩⟩
    have hg : g n ≤ C^2 * varB W N ^K * ((2*varA K)^K * varD W N K ^K) := by
      rw [show g n = poly W N H (y N) n ^ 2 from if_pos eq,← sq_abs]
      refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (bound n hn rough) 2) ?_
      rw [mul_pow, sq (varB W N ^ K), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ (N:ℝ)/W * varD W N K ^ K)).trans_eq ?_
    field_simp
  · exact ⟨(not_lt.mp h).trans (by positivity),fun h' => (h h').elim⟩
#print axioms sieve_combine
end Gaps.Sieve
