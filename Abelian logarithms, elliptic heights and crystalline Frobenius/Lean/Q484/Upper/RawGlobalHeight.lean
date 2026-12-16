import Q484.Upper.RawProperGrowth
import Q484.Upper.RawSimplexGrowth
import Q484.Upper.RawBoxGrowth
import Q484.Upper.RawBasisHeight

namespace Q484.Upper
open Q484.Smooth
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem rawGlobalHeight (α β : Type) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    {d m J L n : ℕ} {t b B H : ℝ} (ht : 12 ≤ t)
    (ha : (Fintype.card α:ℝ) ≤ t) (hb : (Fintype.card β:ℝ) ≤ t)
    (hd : (d:ℝ) ≤ t) (hf : (Fintype.card (α → β):ℝ) ≤ t)
    (hαβ : (Fintype.card (α × β):ℝ) ≤ t)
    (hJ : (J:ℝ) ≤ m*t) (hL : (L:ℝ) ≤ m*t)
    (hb0 : 0 ≤ b) (hb' : b ≤ (2:ℝ)^t)
    (hB : 1 ≤ B) (hB' : B ≤ 2^t) (hH : H ≤ t)
    (hm : (m:ℝ) ≤ 2^t) (hn : (n:ℝ) ≤ 2^((m:ℝ)*t)) :
    (n:ℝ)*(Real.exp (J * H)^Fintype.card (α × β) * globalProperEntryBound α β d m L b) ≤
      (2:ℝ)^((m:ℝ)*t^6) ∧
    (n:ℝ)*(globalProperEntryBound α β d m L b * simplexLoss d J B^Fintype.card (α × β)) ≤
      (2:ℝ)^((m:ℝ)*t^6) := by
  have hp := rawProperGrowth α β ht ha hb hd hf hL hb0 hb'
  have hs := rawSimplexGrowth ht ha hb hd hB hB' hm hJ
  have he := rawBoxGrowth (e:=1) (by linarith : 2 ≤ t) (by simpa using hJ :
    (J:ℝ) ≤ (m:ℝ)*t^1) hH hαβ
  have ht₁ : 1 ≤ t := by linarith
  have h4 : (2:ℝ)^((m:ℝ)*t^4) ≤ (2:ℝ)^((m:ℝ)*t^5) := by
    gcongr <;> norm_num
  have h5 : (2:ℝ)^((m:ℝ)*t) ≤ (2:ℝ)^((m:ℝ)*t^5) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (show t ≤ t^5 by simpa using pow_le_pow_right₀ ht₁ (show 1 ≤ 5 by decide)) (Nat.cast_nonneg _)
  have hv : 0 ≤ simplexLoss d J B ^ Fintype.card (α × β) := by
    unfold simplexLoss
    have : 0 ≤ B := by linarith
    positivity
  have hw : 0 ≤ globalProperEntryBound α β d m L b := by
    unfold globalProperEntryBound
    dsimp only
    exact pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hm5 := rawBasisHeight (m:=m) (n:=n) (R:=t) (z:=(5:ℕ)) (by linarith)
    (by positivity : 0 ≤ Real.exp (J * H)^Fintype.card (α × β)) hv hw
    (by simpa only [Real.rpow_natCast] using hn.trans h5)
    (by simpa only [Real.rpow_natCast] using he.trans h4)
    (by simpa only [Real.rpow_natCast] using hs)
    (by simpa only [Real.rpow_natCast] using hp.trans h4)
  simpa only [show ((5:ℕ):ℝ)+1 = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast] using hm5

end Q484.Upper

