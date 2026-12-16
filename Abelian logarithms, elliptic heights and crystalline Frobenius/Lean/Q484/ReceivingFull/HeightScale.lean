import Q484.PositiveSection.ZeroWordPresentation
import Q484.Readout.NodeMassScale
import Q484.Scales.Paper

namespace Q484.ReceivingFull
open Q484.Local Q484.PositiveSection Q484.Readout Q484.Scales Real Filter
open scoped Topology

private theorem height_log_succ (k : ℕ) : log ((k : ℝ) + 1) ≤ k := by
  simpa using log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) + 1)

theorem height_power (k m : ℕ) :
    log (((k : ℝ) + 1)^m) ≤ (m : ℝ) * k := by
  rw [log_pow]
  exact mul_le_mul_of_nonneg_left (height_log_succ k) (Nat.cast_nonneg _)

private theorem height_indices (l n k a : ℕ) :
    log ((Fintype.card (↥(discIndices l k) × ↥(discIndices n a)) : ℝ) + 1) ≤
      1 + (l : ℝ) * k + (n : ℝ) * a := by
  have hc : (Fintype.card (↥(discIndices l k) × ↥(discIndices n a)) : ℝ) ≤
      ((k : ℝ)+1)^l * ((a : ℝ)+1)^n := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact_mod_cast Nat.mul_le_mul (nodeDiscCount l k) (nodeDiscCount n a)
  have hu : 1 ≤ ((k : ℝ)+1)^l * ((a : ℝ)+1)^n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_pow₀ (by simp))
  refine (log_le_log (by positivity) (show
    (Fintype.card (↥(discIndices l k) × ↥(discIndices n a)) : ℝ) + 1 ≤
      2 * (((k : ℝ)+1)^l * ((a : ℝ)+1)^n) by linarith only [hc,hu])).trans ?_
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), log_mul (by positivity) (by positivity)]
  linarith only [height_power k l, height_power a n,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem height_log_small {X B : ℝ} (hx : 1 ≤ X) (hb : 1 ≤ B)
    (hlog : log X ≤ 2 * B) (k : ℕ) (hk : (k : ℝ) ≤ 3 * X * B) :
    log ((k : ℝ) + 1) ≤ 6 * B := by
  have hx0 : 0 < X := by linarith
  have hb0 : 0 < B := by linarith
  have hu := one_le_mul_of_one_le_of_one_le hx hb
  have hr : (k : ℝ) + 1 ≤ 4 * X * B := by linarith only [hk, hu]
  refine (log_le_log (by positivity) hr).trans ?_
  rw [log_mul (by positivity) hb0.ne', log_mul (by norm_num) hx0.ne']
  linarith only [hlog,hb,log_le_sub_one_of_pos hb0,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

set_option maxHeartbeats 900000 in
theorem height_word (I : Type) [Fintype I] (l k d b : ℕ) (H G X B : ℝ)
    (hx : 1 ≤ X) (hb : 1 ≤ B) (hlog : log X ≤ 2 * B)
    (hk : (k : ℝ) ≤ 2 * X) (hd : (d : ℝ) ≤ X) (hh : H ≤ X)
    (hg : G ≤ B) (hi : (Fintype.card I : ℝ) ≤ B) (he : (b : ℝ) ≤ B)
    (hl : (l : ℝ) ≤ B)
    (hf : log (((Fintype.card I : ℝ)+1)*((b : ℝ)+1)^Fintype.card I) ≤ B) :
    zeroWordHeight I l k d b H G ≤ 32 * X * B := by
  have hx0 : 0 ≤ X := by linarith
  have hb0 : 0 ≤ B := by linarith
  have hxb : X ≤ X * B := le_mul_of_one_le_right hx0 hb
  have hdk : ((d + k*b : ℕ) : ℝ) ≤ 3 * X * B := by
    push_cast
    linarith only [hd, hxb, mul_le_mul hk he (Nat.cast_nonneg _) (by positivity)]
  have hcoef : G + log ((((Fintype.card I : ℝ)+1)*((b : ℝ)+1)^Fintype.card I) *
      (((d + k*b : ℕ) : ℝ) + 1)) ≤ 8 * B := by
    rw [log_mul (by positivity) (by positivity)]
    linarith only [hg, hf, height_log_small hx hb hlog _ hdk]
  have hfac : log (k.factorial : ℝ) ≤ (k : ℝ) * (6 * B) := by
    have hpow : (k.factorial : ℝ) ≤ ((k : ℝ) + 1)^k := by
      exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (Nat.le_succ k) k)
    refine (log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos k)) hpow).trans ?_
    rw [log_pow]
    exact mul_le_mul_of_nonneg_left (height_log_small hx hb hlog k
      (by linarith only [hk,hxb,hx0])) (Nat.cast_nonneg _)
  have h1 := (height_power d (Fintype.card I)).trans (mul_le_mul hi hd (Nat.cast_nonneg _) hb0)
  have h2 := (mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg k)).trans
    (mul_le_mul_of_nonneg_right hk (by positivity))
  have h3 := hfac.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  have h4 := (height_power l k).trans (mul_le_mul hk hl (Nat.cast_nonneg _) (by positivity))
  unfold zeroWordHeight
  linarith only [hh,hxb,h1,h2,h3,h4]

set_option maxHeartbeats 900000 in
theorem height_disc (J : Type) [Fintype J] (n l cut order : ℕ) (H X B : ℝ)
    (hx : 1 ≤ X) (hb : 1 ≤ B) (hc : (cut : ℝ) ≤ X) (ho : (order : ℝ) ≤ X)
    (hn : (n : ℝ) ≤ B) (hl : (l : ℝ) ≤ B)
    (hi : (Fintype.card (Unit ⊕ (Option (Fin n) × J)) : ℝ) ≤ B)
    (hj : (Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℝ) ≤ B)
    (hr : log (2*(n : ℝ)+3) ≤ B) (hh : H ≤ 32 * X * B) :
    zeroDiscHeight J n l cut order H +
      log ((((2*(cut+order)+cut)+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℕ) : ℝ) ≤
        50 * X * B := by
  have hx0 : 0 ≤ X := by linarith
  have hb0 : 0 ≤ B := by linarith
  have hxb := one_le_mul_of_one_le_of_one_le hx hb
  have hk : ((cut+order : ℕ) : ℝ) ≤ 2*X := by push_cast; linarith
  have hdeg : ((2*(cut+order)+cut : ℕ) : ℝ) ≤ 5*X := by push_cast; linarith
  have ht : log ((2*(n : ℝ)+3)^(cut+order)) ≤ 2*X*B := by
    rw [log_pow]
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hk hb0)
  have hu := (height_power (cut+order) (Fintype.card (Unit ⊕ (Option (Fin n) × J)))).trans (mul_le_mul hi hk (Nat.cast_nonneg _) hb0)
  have hv := (height_power (2*(cut+order)+cut) (Fintype.card (Fin n ⊕ (Fin n × Fin n)))).trans
    (mul_le_mul hj hdeg (Nat.cast_nonneg _) hb0)
  have hlast : log ((((2*(cut+order)+cut)+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℕ) : ℝ) ≤
      B * (5*X) := by rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]; exact hv
  have hidx := height_indices l n (cut+order) cut
  have h1 := mul_le_mul hl hk (Nat.cast_nonneg _) hb0
  have h2 := mul_le_mul hn hc (Nat.cast_nonneg _) hb0
  unfold zeroDiscHeight
  rw [log_mul (by positivity) (by positivity)]
  linarith only [hxb,hh,ht,hu,hlast,hidx,h1,h2]

end Q484.ReceivingFull

