import Q484.JointCrystal.CurveWindowDisc
import Q484.Quant.LocalStationRead
namespace Q484.JointCrystal
open Q484.Quant NumberField Module Q484.Readout Q484.Criterion Q484.Smooth Q484.Tensor

open scoped Classical
variable {F : Type} {H rows N s : ℕ}
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

set_option maxHeartbeats 1600000 in
theorem curve_window_station_select {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ) (htpos : 0 < t)

    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (cover : DiscCover F)
    {m k e : ℕ} {L : ℝ} (hm : 0 < m) (hL : L ≤ (m : ℝ))
    (hfield : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ L * ((m ^ k : ℕ) : ℝ) ^ e)
    (M : Matrix (sliceWords rows s × sliceEndpoint H rows N s) (sliceEndpoint H rows N s) F)
    (G : Ideal (RingOfIntegers F)) (hG : G ≠ ⊥)
    (clears : ∀ u v, IdealClears G (M u v))
    (hprice : ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + q +
      t * (Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ)) ≤ cost)
    (coord : (sliceWords rows s × sliceEndpoint H rows N s) → sliceEndpoint H rows N s → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ (M r c) = coord r c (X σ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ Finset.univ.filter good, ‖X i - Y i‖ ≤ δ)
    (bad : (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card (StationStreams (rows*s) (Fintype.card (sliceData H rows N s)) t)) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ i ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card (StationStreams (rows*s) (Fintype.card (sliceData H rows N s)) t)) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) (b : F) :
    ∃ a : F, a - b ∈ sampleShift q (Q484.Upper.nodeRing F) (stationTensor t M) ∧
      ‖rawVector a (stationTensor t M) - ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob (stationRead coord) t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ a‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  exact curve_window_disc_select i hi q t htpos (stationTensor t M) good hgood hconj
    P R B C D cost hp hr hsmall hcost cover hm hL hfield (stationMatrix M)
    (fun _ _ => rfl) G hG (fun _ _ => clears _ _) hprice (stationRead coord)
    (fun _ _ => hc _ _) X Y
    (fun σ => station_matrix_site M σ coord (X σ) (site σ)) hd0 hd1 he bad budget b

end Q484.JointCrystal
