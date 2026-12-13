import GapsBlocksCost

open Finset
namespace Gaps
variable {k m K N : ℕ} {H : Fin K → ℕ} {w : ℕ → ℝ}

def TwoBlocks (k : ℕ) (B : Fin 100 → Finset (Fin K)) (S : Finset (Fin K)) : Prop :=
  ∃ i j, i < j ∧ k ≤ (B i ∩ S).card ∧ k ≤ (B j ∩ S).card

instance (k : ℕ) (B : Fin 100 → Finset (Fin K)) (S : Finset (Fin K)) :
    Decidable (TwoBlocks k B S) := by unfold TwoBlocks; infer_instance

private theorem pairs_eq (S : Finset (Fin K)) :
    (↑(∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else 1 : ℕ) : ℝ) =
    S.card * ((S.card : ℝ) - 1) := by
  push_cast
  have e : ∀ i ∈ S, (∑ j ∈ S, if i = j then (0:ℝ) else 1) = S.card - 1 := by
    intro i hi
    have g : ∀ j : Fin K, (if i = j then (0:ℝ) else 1) =
        1 - (if i = j then 1 else 0) := by intro j; split <;> simp
    simp_rw [g]
    simp [sum_sub_distrib, hi]
  rw [sum_congr rfl e]
  simp; ring

private theorem split_blocks (B : Fin 100 → Finset (Fin K))
    (part : ∀ i, ∃! j, i ∈ B j) (S : Finset (Fin K)) :
    ∑ i, (↑(B i ∩ S).card : ℝ) = S.card := by
  have a : ∀ i, (↑(B i ∩ S).card : ℝ) = ∑ j ∈ S, if j ∈ B i then (1:ℝ) else 0 := by
    intro i
    have e : B i ∩ S = S.filter (· ∈ B i) := by ext; simp [and_comm]
    rw [e, ← sum_filter]; simp
  simp_rw [a]
  rw [sum_comm]
  have b : ∀ j ∈ S, (∑ i, if j ∈ B i then (1:ℝ) else 0) = 1 := by
    intro j _
    obtain ⟨i,hi,u⟩ := part j
    rw [sum_eq_single i]
    · simp [hi]
    · intro x _ ne
      exact if_neg (fun h => ne (u x h))
    · simp
  rw [sum_congr rfl b]
  simp

private def pairs (B : Fin 100 → Finset (Fin K)) (S : Finset (Fin K)) : ℝ :=
  ∑ i, (↑(B i ∩ S).card : ℝ) * ((↑(B i ∩ S).card : ℝ) - 1)

private theorem bad_bound (hk : 0 < k) (hm : 400*k ≤ m)
    (B : Fin 100 → Finset (Fin K)) (part : ∀ i, ∃! j, i ∈ B j)
    (S : Finset (Fin K)) (h : ¬ TwoBlocks k B S) :
    2 * (m:ℝ) * S.card ≤ 2 * (m:ℝ)^2 + pairs B S := by
  let x := fun i => (↑(B i ∩ S).card : ℝ)
  obtain ⟨a,ha⟩ : ∃ a, ∀ i, i ≠ a → x i ≤ k := by
    by_cases ex : ∃ a, k ≤ (B a ∩ S).card
    · obtain ⟨a,ha⟩ := ex
      refine ⟨a, fun i ne => ?_⟩
      have lt : (B i ∩ S).card < k := by
        by_contra! u
        rcases lt_or_gt_of_ne ne with l|l
        · exact h ⟨i,a,l,u,ha⟩
        exact h ⟨a,i,l,ha,u⟩
      unfold x; exact_mod_cast lt.le
    · push Not at ex
      exact ⟨0,fun i _ => by unfold x; exact_mod_cast (ex i).le⟩
  have s : (S.card : ℝ) ≤ x a + 100*k := by
    rw [← split_blocks B part S]
    have t : ∀ i ∈ univ, x i ≤ (if i = a then x a else 0) + k := by
      intro i _
      split
      · subst i; simp
      next ne => simpa using ha i ne
    simpa [sum_add_distrib] using sum_le_sum t
  have p : x a * (x a - 1) ≤ pairs B S := by
    unfold pairs
    apply single_le_sum _ (mem_univ a)
    intro i _
    unfold x
    rcases Nat.eq_zero_or_pos (B i ∩ S).card with he|hp
    · simp [he]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hp))
  have m1 : (400:ℝ)*k ≤ m := by exact_mod_cast hm
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have mp : (0:ℝ) ≤ m := by positivity
  have aux : 0 ≤ ((m:ℝ)-400)*((m:ℝ)+1) := mul_nonneg (by linarith) (by positivity)
  linarith only [p, aux, m1, k1, sq_nonneg (x a - (m:ℝ) - 1/2), mul_le_mul_of_nonneg_left s mp,
    mul_le_mul_of_nonneg_left m1 mp]

private theorem pair_total (h : Moments m N H w) (hK : 0 < K)
    (B : Fin 100 → Finset (Fin K)) (size : ∀ i, (B i).card * 100 = K) :
    (∑ n ∈ Ioc N (2*N), w n * pairs B (selected H n)) ≤ 64/25 * (m:ℝ)^2 := by
  unfold pairs
  simp_rw [mul_sum]
  rw [sum_comm]
  have each (i : Fin 100) :
      (∑ n ∈ Ioc N (2*N), w n * ((↑(B i ∩ selected H n).card : ℝ) *
        ((↑(B i ∩ selected H n).card : ℝ) - 1))) ≤ 16/625 * (m:ℝ)^2 := by
    have a := h.pair_cost (B i) (fun x y => if x = y then 0 else 1) (by simp)
    simp_rw [pairs_eq] at a
    apply le_trans a
    have s : (↑(B i).card : ℝ) = K / 100 := by
      rw [eq_div_iff (by norm_num : (100:ℝ) ≠ 0)]
      exact_mod_cast size i
    rw [s]
    calc
      _ ≤ 256 * ((m:ℝ)/K)^2 * ((K/100:ℝ)*(K/100:ℝ)) := by
        gcongr
        linarith
      _ = _ := by field_simp; ring
  have z := sum_le_sum (s := univ) (fun i _ => each i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  linarith only [z]

theorem Moments.blocks (h : Moments m N H w) (hk : 0 < k) (hm : 400*k ≤ m) (hK : 0 < K)
    (B : Fin 100 → Finset (Fin K)) (size : ∀ i, (B i).card * 100 = K)
    (part : ∀ i, ∃! j, i ∈ B j) :
    (11/50 : ℝ)*m/K ≤ ∑ n ∈ Ioc N (2*N), if TwoBlocks k B (selected H n) then w n else 0 := by
  have point (n : ℕ) :
      2 * m * (w n * (selected H n).card) ≤ w n * (2 * (m:ℝ)^2) + w n * pairs B (selected H n)
        + (2 * (m:ℝ) * K) * (if TwoBlocks k B (selected H n) then w n else 0) := by
    have hw := h.nonneg n
    split
    · have s : ((selected H n).card:ℝ) ≤ K := by
        exact_mod_cast (show (selected H n).card ≤ K by simpa using card_le_univ (selected H n))
      have p : 0 ≤ pairs B (selected H n) := by
        unfold pairs
        simp_rw [← pairs_eq]
        positivity
      nlinarith only [mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 2 * m * w n by positivity),
        mul_nonneg hw p, show 0 ≤ w n * (2 * (m:ℝ)^2) by positivity]
    next hb =>
      linarith only [mul_le_mul_of_nonneg_left (bad_bound hk hm B part (selected H n) hb) hw]
  have agg := sum_le_sum (s := Ioc N (2*N)) (fun n _ => point n)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, h.norm, ← mul_sum] at agg
  have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < K)]
  apply le_of_mul_le_mul_left _ mp
  linarith only [agg, pair_total h hK B size, mul_le_mul_of_nonneg_left h.mean mp.le]

theorem Moments.blocks_exists (h : Moments m N H w) (hk : 0 < k) (hm : 400*k ≤ m) (hK : 0 < K)
    (B : Fin 100 → Finset (Fin K)) (size : ∀ i, (B i).card * 100 = K)
    (part : ∀ i, ∃! j, i ∈ B j) :
    ∃ n ∈ Ioc N (2*N), 0 < w n ∧ TwoBlocks k B (selected H n) := by
  have mp : 0 < m := by omega
  have a := h.blocks hk hm hK B size part
  have p := lt_of_lt_of_le (by positivity : (0:ℝ) < 11/50*m/K) a
  by_contra! bad
  apply (not_le.mpr p)
  apply sum_nonpos
  intro n hn
  split
  next yes => exact le_of_not_gt (fun hp => bad n hn hp yes)
  exact le_rfl
#print axioms Moments.blocks
#print axioms Moments.blocks_exists
end Gaps
