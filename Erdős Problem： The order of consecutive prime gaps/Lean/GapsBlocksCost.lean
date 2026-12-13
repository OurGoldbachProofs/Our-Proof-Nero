import GapsBase

open Finset
namespace Gaps
variable {k m K M N : ℕ} {H : Fin K → ℕ} {w : ℕ → ℝ}

theorem Moments.pair_cost (h : Moments m N H w) (A : Finset (Fin K))
    (f : Fin K → Fin K → ℕ) (diag : ∀ i, f i i = 0) :
    (∑ n ∈ Ioc N (2*N), w n * (↑(∑ i ∈ A ∩ selected H n,
      ∑ j ∈ A ∩ selected H n, f i j) : ℝ)) ≤
    256 * ((m : ℝ)/K)^2 * (↑(∑ i ∈ A, ∑ j ∈ A, f i j) : ℝ) := by
  have unfold_cost (n : ℕ) : w n * (↑(∑ i ∈ A ∩ selected H n,
      ∑ j ∈ A ∩ selected H n, f i j) : ℝ) =
      ∑ i ∈ A, ∑ j ∈ A, (if i ∈ selected H n ∧ j ∈ selected H n then w n else 0) * (f i j : ℝ) := by
    have eq : A ∩ selected H n = A.filter (· ∈ selected H n) := by ext; simp
    simp only [eq, Nat.cast_sum, sum_filter, mul_sum, mul_ite, mul_zero]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ selected H n <;> simp [hi, ite_mul, mul_sum]
  simp_rw [unfold_cost]
  rw [sum_comm]
  simp only [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  by_cases eq : i = j
  · simp [eq, diag]
  exact mul_le_mul_of_nonneg_right (h.pair i j eq) (by positivity)

theorem Moments.run (h : Moments k N H w) (hk : 0 < k) (hM : k ≤ M) (hK : 0 < K)
    (cost : Fin K → Fin K → ℕ)
    (bound : (∑ i, ∑ j, if i < j then cost i j else 0)*M ≤ K^2) :
    ∃ n ∈ Ioc N (2*N), 0 < w n ∧ 2*k*512 + (∑ i ∈ selected H n,
      ∑ j ∈ selected H n, if i<j then cost i j else 0) ≤ 512*(selected H n).card := by
  let f := fun i j => if i < j then cost i j else 0
  let T := fun n => ∑ i ∈ selected H n, ∑ j ∈ selected H n, f i j
  have b := Nat.le_trans (Nat.mul_le_mul_left _ hM) bound
  have b' : (↑(∑ i, ∑ j, f i j) : ℝ)*k ≤ (K:ℝ)^2 := by exact_mod_cast b
  have e := h.pair_cost univ f (by simp [f])
  simp only [univ_inter] at e
  have cap : (∑ n ∈ Ioc N (2*N), w n * (T n : ℝ)) ≤ 256 * (k:ℝ) := by
    apply le_trans e
    rw [div_pow]
    field_simp
    nlinarith
  by_contra! hn
  obtain ⟨n,hn',hw⟩ : ∃ n ∈ Ioc N (2*N), 0 < w n := by
    by_contra! all
    have a := sum_nonpos all
    rw [h.norm] at a
    norm_num at a
  have diff : ∀ i ∈ Ioc N (2*N), 0 < w i →
      512 * (w i * (selected H i).card) < w i * (1024 * k : ℝ) + w i * T i := by
    intro i hi hwi
    have t : 512 * ((selected H i).card : ℝ) < 2 * (k:ℝ) * 512 + T i := by
      exact_mod_cast hn i hi hwi
    linarith only [mul_lt_mul_of_pos_left t hwi]
  have lt := sum_lt_sum (s := Ioc N (2*N))
    (f := fun i => 512 * (w i * (selected H i).card))
    (g := fun i => w i * (1024 * k : ℝ) + w i * T i)
    (fun i hi => by
      rcases (h.nonneg i).eq_or_lt with he|hp
      · simp [← he]
      exact (diff i hi hp).le) ⟨n,hn',diff n hn' hw⟩
  rw [← mul_sum, sum_add_distrib, ← sum_mul, h.norm] at lt
  linarith only [lt, cap, h.mean]
#print axioms Moments.run
end Gaps
