import Mathlib

namespace Q484.MovingCompare

private theorem twice_rpow_bound {x y t : ℝ} (hx : x ≤ 2^t) (hy : y ≤ 2^t) :
    x+y ≤ 2^(t+1) := by
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, mul_two]
  exact add_le_add hx hy

set_option maxHeartbeats 600000 in
theorem orbit_factor_loss {u k : ℕ} {W R U V E precision : ℝ} {n b : ℕ}
    (hW : 1 ≤ W) (hu : 1 ≤ (u:ℝ)) (hR0 : 0 ≤ R) (hR : R ≤ 2^(20*W))
    (hn : (n:ℝ) ≤ 2^W) (hb : (b:ℝ) ≤ 2^W)
    (hU0 : 0 ≤ U) (hU : U ≤ 2^(precision/3))
    (hV0 : 0 ≤ V) (hV : V ≤ 2^(precision/3))
    (hE0 : 0 ≤ E) (hE : E ≤ 2^(10*(u:ℝ)*W))
    (hprec : 200*(u:ℝ)*W ≤ precision) (hk : precision ≤ (k:ℝ)) :
    0 ≤ (n:ℝ)^2 * U * R * V + E ∧
    (n:ℝ) * (R * V) ≤ 2^k ∧
    (n:ℝ) * (U * R) ≤ 2^k ∧
    E ≤ 2^k ∧
    E + ((n:ℝ)^2 * U * R * V + E) ≤ 2^k ∧
    (b:ℝ) * ((n:ℝ)^2 * U * R * V + E) ≤ 2^k := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have hwu : W ≤ (u:ℝ)*W := le_mul_of_one_le_left (by linarith) hu
  have hmono : ∀ {x y : ℝ}, x ≤ y → (2:ℝ)^x ≤ 2^y :=
    fun h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have hpow : ∀ {x : ℝ}, x ≤ (k:ℝ) → (2:ℝ)^x ≤ 2^k := by
    intro x hx
    simpa only [Real.rpow_natCast] using hmono hx
  have hsmall : E ≤ 2^(22*W + 2*precision/3) :=
    hE.trans (hmono (by linarith only [hprec,hwu,hW]))
  have hprod : (n:ℝ)^2 * U * R * V ≤ 2^(22*W + 2*precision/3) := by
    calc
      _ ≤ ((2:ℝ)^W)^2 * 2^(precision/3) * 2^(20*W) * 2^(precision/3) := by
        gcongr
      _ ≤ _ := by
        rw [sq, ← Real.rpow_add h2, ← Real.rpow_add h2, ← Real.rpow_add h2,
          ← Real.rpow_add h2]
        apply hmono
        linarith
  have hs := twice_rpow_bound hprod hsmall
  refine ⟨by positivity, ?_, ?_, hE.trans (hpow (by linarith)), ?_, ?_⟩
  · calc
      _ ≤ (2:ℝ)^W * (2^(20*W) * 2^(precision/3)) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add h2, ← Real.rpow_add h2]
        exact hpow (by linarith)
  · calc
      _ ≤ (2:ℝ)^W * (2^(precision/3) * 2^(20*W)) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add h2, ← Real.rpow_add h2]
        exact hpow (by linarith)
  · have he' : E ≤ 2^(22*W + 2*precision/3 + 1) :=
      hsmall.trans (hmono (by linarith))
    exact (twice_rpow_bound he' hs).trans (hpow (by linarith))
  · refine (mul_le_mul hb hs (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add h2]
    exact hpow (by linarith)

end Q484.MovingCompare
