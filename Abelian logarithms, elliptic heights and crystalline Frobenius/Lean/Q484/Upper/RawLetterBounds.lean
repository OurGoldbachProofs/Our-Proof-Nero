import Q484.Upper.RawGlobalHeight
import Q484.Compression.CosetEntryPower

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable (α β : Type) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)] {d m J J₀ N n : ℕ}
local notation "S₀" => (fullSelectionIndices α (β × Fin d))
local notation "P₀" => ↥(S₀ᶜ)
local notation "F₀" => (collapsedFull P₀ (α → β))

private theorem rawLetterCorner {t H : ℝ} (ht : 12 ≤ t)
    (ha : (Fintype.card α:ℝ) ≤ t) (hf : (Fintype.card (α → β):ℝ) ≤ t)
    (hJ : (J:ℝ) ≤ m*t) (hU : (N:ℝ)*J₀ ≤ 2^t) (hH : H ≤ 2^t)
    (hc : (Fintype.card ↥S₀:ℝ) ≤ 2^t)
    (hs : (Fintype.card (P₀ ⊕ (α → β)):ℝ) ≤ 2^t) :
    cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H ≤ (2:ℝ)^((m:ℝ)*t^10) := by
  let A := ⌈t⌉₊
  have ht0 : 0 ≤ t := by linarith
  have hA : (A:ℝ) ≤ 2*t := by unfold A; linarith [Nat.ceil_lt_add_one ht0]
  have hp : (2:ℝ)^t ≤ 2^A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil t)
  have hf' : ((F₀).card:ℝ) ≤ t := by
    simpa only [collapsedFull, Finset.card_map, Finset.card_univ] using hf
  let K := J + (F₀).card*(m-1)-1
  have hk : (K:ℝ) ≤ 2*m*t := by
    have h : K ≤ J + (F₀).card*m := (Nat.sub_le _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    linarith [mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg (α := ℝ) m)]
  let D := A + (A + A * Fintype.card α + A)
  have hd : (D:ℝ) ≤ 3*t^2 := by
    unfold D
    push_cast
    nlinarith [mul_le_mul hA ha (Nat.cast_nonneg _) (by positivity)]
  refine (cornerEntryBound_le_exp α β (Fin d) m J A A A A (D*K) (by positivity)
    (hU.trans hp) (hH.trans hp) (hc.trans hp) (hs.trans hp) le_rfl).trans ?_
  rw [← Real.rpow_natCast, Nat.cast_mul]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  refine (mul_le_mul hd hk (Nat.cast_nonneg _) (by positivity)).trans ?_
  calc
    _ = (m:ℝ)*(6*t^3) := by ring
    _ ≤ (m:ℝ)*t^4 := mul_le_mul_of_nonneg_left (by
      rw [pow_succ t 3, mul_comm (6:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Nat.cast_nonneg _)
    _ ≤ (m:ℝ)*t^10 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide)) (Nat.cast_nonneg _)

theorem rawLetterBounds {R₀ c b₁ H₁ H : ℝ} (hR : 0 ≤ R₀) (ht : 12 ≤ R₀^c)
    (ha : (Fintype.card α:ℝ) ≤ R₀^c) (hb : (Fintype.card β:ℝ) ≤ R₀^c)
    (hd : (d:ℝ) ≤ R₀^c) (hf : (Fintype.card (α → β):ℝ) ≤ R₀^c)
    (hαβ : (Fintype.card (α × β):ℝ) ≤ R₀^c)
    (hJ₀ : (J₀:ℝ) ≤ m*R₀^c) (hJ : (J:ℝ) ≤ m*R₀^c)
    (hb₁ : 1 ≤ b₁) (hb' : b₁ ≤ (2:ℝ)^(R₀^c)) (hH₁ : H₁ ≤ R₀^c)
    (hm : (m:ℝ) ≤ 2^(R₀^c)) (hn : (n:ℝ) ≤ 2^((m:ℝ)*R₀^c))
    (hU : (N:ℝ)*J₀ ≤ 2^(R₀^c)) (hH : H ≤ 2^(R₀^c))
    (hc : (Fintype.card ↥S₀:ℝ) ≤ 2^(R₀^c))
    (hs : (Fintype.card (P₀ ⊕ (α → β)):ℝ) ≤ 2^(R₀^c)) :
    (n:ℝ) * (Real.exp (J₀ * H₁) ^ Fintype.card (α × β) *
      globalProperEntryBound α β d m J b₁) ≤ (2:ℝ)^((m:ℝ)*R₀^(10*c)) ∧
    (n:ℝ) * (globalProperEntryBound α β d m J b₁ *
      simplexLoss d J₀ b₁ ^ Fintype.card (α × β)) ≤ (2:ℝ)^((m:ℝ)*R₀^(10*c)) ∧
    0 ≤ cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H ∧
    cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H ≤ (2:ℝ)^((m:ℝ)*R₀^(10*c)) := by
  obtain ⟨hv,ha'⟩ := rawGlobalHeight α β ht ha hb hd hf hαβ hJ₀ hJ
    (zero_le_one.trans hb₁) hb' hb₁ hb' hH₁ hm hn
  rw [show R₀^(10*c) = (R₀^c)^10 by
    rw [mul_comm (10:ℝ), Real.rpow_mul hR, Real.rpow_ofNat]]
  have hle : (2:ℝ)^((m:ℝ)*(R₀^c)^6) ≤ (2:ℝ)^((m:ℝ)*(R₀^c)^10) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ R₀^c) (by decide)) (Nat.cast_nonneg _))
  refine ⟨hv.trans hle, ha'.trans hle, ?_, rawLetterCorner α β ht ha hf hJ hU hH hc hs⟩
  unfold cornerEntryBound
  dsimp only
  exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _

end Q484.Upper