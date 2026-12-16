import Q484.MovingCompare.CoordinateLetterVolume

namespace Q484.MovingCompare
open Q484.Tensor Q484.Compression Q484.Smooth Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem tile_volume {N b f l H d u ρ C w Q idx : ℕ} {β η : ℝ}
    (hn : 0 < N) (hh : 0 < H) (hd : 0 < d) (hu : 2 ≤ u)
    (hidx : 0 < idx) (hq : 0 < Q)
    (hfreq : C * (idx * N^w) = N^b)
    (htile : Q*f*2*u^300 ≤ idx)
    (hgrid : 2^l*(b*f)*2*u^300 ≤ 2^l*(N/2^l))
    (hcap : H*N^(b*f) ≤ 2^(u/2))
    (data : Fin d ≃ sliceData H (b*f) N l)
    (hbudget : (Q:ℝ)/idx ≤ (2:ℝ)^w * exp (-(η/2 * log β)))
    (haux : log d + log H + 1 + 7*log 2 + 600*log u ≤ (f:ℝ)*(η/2 * log β - w))
    (hrank : (ρ:ℝ) ≤ ((H*N^(b*f):ℕ):ℝ)*((u:ℝ)^500)⁻¹) :
    LetterVolume (b*f*l) d u ((C*N^w*Q)^f) (tileRows idx Q ^ f) H ρ := by
  let A := (C*N^w*Q)^f
  let I := tileRows idx Q ^ f
  have hx : H*N^(b*f) = idx^f * ((C*N^w)^f*H) := by
    rw [pow_mul,← hfreq]
    simp only [mul_pow]
    ring
  have hy : A*I*H = (tileRows idx Q*Q)^f * ((C*N^w)^f*H) := by
    unfold A I
    simp only [mul_pow]
    ring
  have hlo : H*N^(b*f) ≤ A*I*H := by
    rw [hx,hy]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (tileRows_cover idx Q hq) _)
  have hhi : idx^f*(A*I*H) ≤ (idx+Q-1)^f*(H*N^(b*f)) := by
    rw [hx,hy,← mul_assoc (idx^f) ((tileRows idx Q*Q)^f),
      ← mul_assoc ((idx+Q-1)^f) (idx^f),mul_comm (idx^f) ((tileRows idx Q*Q)^f)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (show tileRows idx Q * Q ≤ idx+Q-1 from Nat.div_mul_le_self _ _) f))
  have hp : 0 < A*I*H := (show 0 < H*N^(b*f) by positivity).trans_le hlo
  have ha : 0 < A := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp
  have hi : 0 < I := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp
  have hlabel : ((H*N^(b*f):ℕ):ℝ) ≤ H*(N:ℝ)^(b*f)*(1+1/(u:ℝ)^300) := by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have vol := (packed_input_volume hu hcap hh (tileRatioCancel htile hu hidx hhi)
    hlabel (sliceRatio hgrid hu data)).2.2
  refine ⟨ha,hi,hh,vol,uniform_gain A I H (b*f*l) u d (by omega) hd ha hi hh vol ?_,
    hrank.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  · unfold I
    rw [Nat.cast_pow]
    exact haux.trans (coordinate_repeat_gain idx Q f w β η hidx hq hbudget)
  · exact_mod_cast hlo

end Q484.MovingCompare

