import GapsBase
open Finset
open scoped Classical
namespace Gaps

private theorem mean_of_single {K N m : ℕ} {H : Fin K → ℕ} {v : ℕ → ℝ}
    (hk : 0 < K)
    (sing : ∀ i, (5/2 : ℝ)*(m/K) ≤
      ∑ n ∈ Ioc N (2*N), if i ∈ selected H n then v n else 0) :
    (5/2 : ℝ)*m ≤ ∑ n ∈ Ioc N (2*N), v n * (selected H n).card := by
  calc
    (5/2 : ℝ)*m = ∑ _ : Fin K, (5/2 : ℝ)*(m/K) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hp : (0:ℝ) < K := by exact_mod_cast hk
      field_simp
    _ ≤ ∑ i : Fin K, ∑ n ∈ Ioc N (2*N), if i ∈ selected H n then v n else 0 :=
      sum_le_sum (fun i _ => sing i)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun n _ => ?_)
      rw [← sum_filter]
      simp [nsmul_eq_mul,mul_comm,selected]

theorem normalize_good {K N m : ℕ} {H : Fin K → ℕ} {w : ℕ → ℝ} {B : Set ℕ} {S : ℝ}
    (hm : 0 < m) (mk : m ≤ K) (hS : 0 < S)
    (nonneg : ∀ n, 0 ≤ w n)
    (mass : 0.98*S ≤ ∑ n ∈ Ioc N (2*N), w n)
    (upper : (∑ n ∈ Ioc N (2*N), w n) ≤ 1.01*S)
    (sing : ∀ i, 2.7*((m:ℝ)/K)*S ≤ ∑ n ∈ Ioc N (2*N), if i ∈ selected H n then w n else 0)
    (pair : ∀ i j, i ≠ j → (∑ n ∈ Ioc N (2*N),
      if i ∈ selected H n ∧ j ∈ selected H n then w n else 0) ≤ 230*((m:ℝ)/K)^2*S)
    (bad : (∑ n ∈ (Ioc N (2*N)).filter (· ∈ B), w n) ≤ 0.01*((m:ℝ)/K)*S) :
    ∃ v, Moments m N H v ∧ (∀ n, 0 < v n → n ∉ B ∧ 0 < w n) ∧
      (∀ n, v n ≤ 2*w n/S) := by
  let g := fun n => if n ∈ B then 0 else w n
  let T := ∑ n ∈ Ioc N (2*N), g n
  have hp : (0:ℝ) < K := by exact_mod_cast hm.trans_le mk
  have q : (m:ℝ)/K ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast mk) hp.le
  have ng (n) : 0 ≤ g n := by unfold g; split <;> simp [nonneg]
  have gw (n) : g n ≤ w n := by unfold g; split <;> simp [nonneg]
  have up : T ≤ 1.01*S := (sum_le_sum (fun i _ => gw i)).trans upper
  rw [sum_filter] at bad
  have lo : 0.97*S ≤ T := by
    have split_mass : T + (∑ n ∈ Ioc N (2*N), if n ∈ B then w n else 0) =
        ∑ n ∈ Ioc N (2*N), w n := by
      unfold T
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      unfold g
      split <;> simp
    linarith only [mass,split_mass,bad,mul_le_mul_of_nonneg_right q hS.le]
  have pos : 0 < T := lt_of_lt_of_le (by positivity) lo
  refine ⟨fun n => g n / T,⟨fun n => div_nonneg (ng n) pos.le,?_,?_,?_⟩,?_,?_⟩
  · rw [← sum_div]
    exact div_self pos.ne'
  · apply mean_of_single (hm.trans_le mk)
    intro i
    have h : (∑ n ∈ Ioc N (2*N), if i ∈ selected H n then w n else 0) ≤
        (∑ n ∈ Ioc N (2*N), if i ∈ selected H n then g n else 0) +
        (∑ n ∈ Ioc N (2*N), if n ∈ B then w n else 0) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun n _ => ?_
      unfold g
      split_ifs <;> simp [nonneg]
    rw [← sum_filter,← sum_div, sum_filter, le_div_iff₀ pos]
    linarith only [h,bad,sing i,mul_le_mul_of_nonneg_left up
      (show (0:ℝ) ≤ (m:ℝ)/K by positivity),show (0:ℝ) ≤ (m:ℝ)/K*S by positivity]
  · intro i j ne
    rw [← sum_filter,← sum_div,div_le_iff₀ pos]
    have h := pair i j ne
    rw [← sum_filter] at h
    apply le_trans ((sum_le_sum (fun n _ => gw n)).trans h)
    linarith only [mul_le_mul_of_nonneg_left lo (sq_nonneg ((m:ℝ)/K)),
      show (0:ℝ) ≤ ((m:ℝ)/K)^2*S by positivity]
  · intro n h
    have hp' := (lt_div_iff₀ pos).mp h
    by_cases hn : n ∈ B
    · simp [g,hn] at hp'
    · exact ⟨hn,by simpa [g,hn] using hp'⟩
  · intro n
    rw [div_le_div_iff₀ pos hS]
    apply le_trans (mul_le_mul_of_nonneg_right (gw n) hS.le)
    linarith only [mul_le_mul_of_nonneg_left lo (nonneg n),mul_nonneg (nonneg n) hS.le]
#print axioms normalize_good
end Gaps
