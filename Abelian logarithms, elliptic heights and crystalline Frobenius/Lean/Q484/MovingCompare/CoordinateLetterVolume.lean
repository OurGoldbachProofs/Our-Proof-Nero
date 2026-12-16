import Q484.Tensor.CoordinateCards
import Q484.Tensor.InputVolume
import Q484.Tensor.SliceRatio

import Q484.Tensor.CoordinateVolume
import Q484.Tensor.CoordinateGain
import Q484.MovingCompare.LetterInput
namespace Q484.MovingCompare
open Q484.Tensor Real
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem coordinateLetterVolume {σ Λ D W : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Λ] [Fintype D] [Fintype W] {n₀ N : ℕ} [NeZero N] (full : Finset σ)
    (H : AddSubgroup (Fin n₀ → ZMod N)) [Fintype H]
    (m J k d₀ : ℕ) (e : Λ ≃ D × H) (q : Fin n₀ → ℕ) (hq : ∀ i, 0 < q i)
    [∀ i, NeZero (N * q i)] (hm : m * Nat.card H = d₀ * N ^ Fintype.card (Fin n₀))
    {H₁ m₁ N₁ s₁ d U : ℕ} {Y₁ : Type} [Fintype Y₁]
    (e₁ : (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)) ≃ Fin H₁ × Y₁)
    (data : Fin d ≃ sliceData H₁ m₁ N₁ s₁)
    (hu : 2 ≤ U) (hd : 0 < d₀)
    (ht : (∏ i, q i)*full.card*2*U^300 ≤ d₀)
    (hf : 2^s₁*m₁*2*U^300 ≤ 2^s₁*(N₁/2^s₁))
    (hl : (Fintype.card Y₁:ℝ) ≤ (N₁:ℝ)^m₁*(1+1/(U:ℝ)^300)) :
    let A := ↥full → AddChar (faceBox (fun i => N * q i)) ℂ
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N)))
    let active := (↥full → D) × A
    let passive := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let X := ((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)
    0 < Fintype.card X → Fintype.card X ≤ 2^(U/2) →
    ∀ (β η : ℝ) (ρ : ℕ), 0 < d →
    ((∏ i, q i : ℕ):ℝ) / d₀ ≤ (2:ℝ)^n₀ * exp (-(η/2 * log β)) →
    log d + log (Fintype.card passive) + 1 + 7*log 2 + 600*log U ≤
      (full.card:ℝ)*(η/2 * log β - n₀) →
    (ρ : ℝ) ≤ (Fintype.card X : ℝ) * ((U:ℝ)^500)⁻¹ →
    LetterVolume (m₁*s₁) d U (Fintype.card active) (Fintype.card I) (Fintype.card passive) ρ := by
  intro A I Y active passive X hx hX β η ρ hd' hbudget haux hrank
  obtain ⟨ha,hi,hy,_,_,hvol⟩ := coordinate_volume full H m J k d₀ e q hq hm
    e₁ data hu hd ht hf hl hx hX
  obtain ⟨_,he,hgain⟩ := coordinate_gain_repacked (D := D) (W := W) (N := N) full q J k
    (m₁*s₁) U d d₀ β η (by omega) hd' hd hq hbudget ha hi hy hvol haux
  have hlo := (coordinate_card_compare (W := W) full H m J k d₀ e q hq hm).1
  rw [← he] at hlo
  have hpos : 0 < Fintype.card active * Fintype.card I * Fintype.card passive := hx.trans_le hlo
  have ha' : 0 < Fintype.card active := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hpos
  have hy' : 0 < Fintype.card passive := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hpos
  refine ⟨ha',hi,hy',?_,hgain,hrank.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  · rw [← Nat.cast_mul,← Nat.cast_mul,he,Nat.cast_mul,Nat.cast_mul]
    exact hvol
  · exact_mod_cast hlo

end Q484.MovingCompare
