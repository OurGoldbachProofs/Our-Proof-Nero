import Q484.Tensor.PackedAxis
import Q484.Tensor.PackedRank
import Q484.Tensor.PackedGap
import Q484.Tensor.PackedVolume
import Q484.Spectral.StationBudget

namespace Q484.Tensor
open Q484.Spectral Real Q484.Upper Q484.Criterion
open scoped Classical

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

theorem packed_systems {s d t U A : ℕ} {I H Γ J : Type}
    [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    (F : StationFamily s U Γ) (ρ : J → ℕ)
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues)
    (ha : 0 < A) (hi : 0 < Fintype.card I) (hh : 0 < Fintype.card H)
    (hd : 0 < d) (hu : 2 ≤ U) (hs : s + 1 ≤ U)
    (hc : A * Fintype.card I ≤ 2^U)
    (vol : (A:ℝ)*Fintype.card I*Fintype.card H ≤ 2^s*d*(1+1/(U:ℝ)^200))
    (gain : 7 * log 2 + 600 * log U ≤
      (s:ℝ)*log 2 - log A - 2*log (Fintype.card H))
    (rank : ∀ j, (ρ j:ℝ) ≤ (A:ℝ)*Fintype.card I*Fintype.card H*((U:ℝ)^500)⁻¹) :
    let c := logb 2 ((packingRepeat A U : ℝ) * Fintype.card I)
    let h := logb 2 ((packingBound A (packingRepeat A U) s : ℝ) * Fintype.card H)
    0 ≤ c ∧ 0 ≤ h ∧ c + h ≤ (s:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧
    1 ≤ (s:ℝ) - 2*h ∧
    ∀ j, ∀ ω : planeImage F.chain d t, Nonempty (PhysicalSystem s d t A (ρ j) I H
      (imageSystem F.chain d t ω) F.scale (edgeExpense s (stationAbscissa s U) U c h)) := by
  intro c h
  have hr := packingRepeat_pos A U
  have hb := packingHeight_pos (U := U) s ha
  have hc' := packed_axis (Nat.mul_pos hr hi)
  have hh' := packed_axis (Nat.mul_pos hb hh)
  simp only [Nat.cast_mul] at hc' hh'
  refine ⟨hc'.1, hh'.1, ?_, packedGap A _ U s ha hh (by omega) (by omega) gain, ?_⟩
  · simpa only [c,h,packingRepeat,logb,one_div] using packedVolume A _ _ s d U ha hi hh hd hu hs vol
  · intro j ω
    refine ⟨F.physicalBudget ω c h hr lower tree extn wires
      (packed_repeat_cost ha hi hc) ?_ ?_ (packedRank I H hr (Nat.cast_nonneg U) (rank j))⟩
    · simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hc'.2
    · simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hh'.2

end Q484.Tensor
