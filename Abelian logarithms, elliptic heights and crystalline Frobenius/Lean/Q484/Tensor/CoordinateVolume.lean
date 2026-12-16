import Q484.Tensor.CoordinateCards
import Q484.Tensor.InputVolume
import Q484.Tensor.SliceRatio

namespace Q484.Tensor
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem coordinate_volume {σ Λ D W : Type} [Fintype σ] [DecidableEq σ]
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
    let X := ((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)
    0 < Fintype.card X → Fintype.card X ≤ 2^(U/2) →
    0 < Fintype.card A ∧ 0 < Fintype.card I ∧ 0 < Fintype.card Y ∧
    Fintype.card A * Fintype.card I ≤ 2^U ∧
    Fintype.card ((Y × A) × I) ≤ 2^U ∧
    (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y ≤ 2^(m₁*s₁)*d*(1+1/(U:ℝ)^200) := by
  intro A I Y X hx hX
  obtain ⟨hlo,hhi⟩ := coordinate_card_compare (W := W) full H m J k d₀ e q hq hm
  have hpos : 0 < Fintype.card A * Fintype.card I * Fintype.card Y := hx.trans_le hlo
  have hy : 0 < Fintype.card Y := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hpos
  have ha : 0 < Fintype.card A := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hpos
  have hi : 0 < Fintype.card I := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hpos
  have hlabel : (Fintype.card X : ℝ) ≤ (H₁:ℝ)*(N₁:ℝ)^m₁*(1+1/(U:ℝ)^300) := by
    rw [Fintype.card_congr e₁,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  obtain ⟨hc,hv,hvol⟩ := packed_input_volume hu hX hy
    (tileRatioCancel ht hu hd hhi) hlabel (sliceRatio hf hu data)
  refine ⟨ha,hi,hy,hc,?_,hvol⟩
  rw [Fintype.card_prod,Fintype.card_prod,mul_assoc,mul_comm (Fintype.card Y)]
  exact hv

end Q484.Tensor
