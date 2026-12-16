import Q484.MovingCompare.PadRatio
import Q484.MovingCompare.TileVolume

namespace Q484.MovingCompare
open Q484.Compression
set_option maxHeartbeats 1000000

theorem pad_card {N b f H C w Q idx : ℕ} {R : ℝ}
    (hR : 1 ≤ R) (hidx : 0 < idx)
    (hfreq : C * (idx * N^w) = N^b)
    (htile : (Q:ℝ)*f*2*R^30 ≤ idx) :
    ((((C*N^w*Q)^f * tileRows idx Q ^ f * H - H*N^(b*f)):ℕ):ℝ) * R^30 ≤
      ((H*N^(b*f):ℕ):ℝ) := by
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
  have hhi : idx^f*(A*I*H) ≤ (idx+Q-1)^f*(H*N^(b*f)) := by
    rw [hx,hy,← mul_assoc (idx^f) ((tileRows idx Q*Q)^f),
      ← mul_assoc ((idx+Q-1)^f) (idx^f),mul_comm (idx^f) ((tileRows idx Q*Q)^f)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (show tileRows idx Q * Q ≤ idx+Q-1 from Nat.div_mul_le_self _ _) f))
  exact padRatio hR htile hidx hhi

end Q484.MovingCompare
