import Q484.Criterion.DiscSampleBound
import Q484.Quant.SampleCost
import Q484.Upper.NodeLocal

namespace Q484.JointCrystal
open NumberField Module Q484.Readout Q484.Criterion Q484.Smooth Q484.Tensor

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem curve_window_disc_select {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ) (htpos : 0 < t)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (cover : DiscCover F)
    {m k e : ℕ} {L : ℝ} (hm : 0 < m) (hL : L ≤ (m : ℝ))
    (hfield : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ L * ((m ^ k : ℕ) : ℝ) ^ e)
    (M : Matrix U V F) (hM : ∀ r c, A (r,c) = ∏ l, M (r l) (c l))
    (G : Ideal (RingOfIntegers F)) (hG : G ≠ ⊥)
    (clears : ∀ u v, IdealClears G (M u v))
    (hprice : ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + q +
      t * (Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ)) ≤ cost)
    (coord : U → V → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ (A (r,c)) = ∏ k : Fin t, coord (r k) (c k) (X σ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ Finset.univ.filter good, ‖X i - Y i‖ ≤ δ)
    (bad : (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ i ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) (b : F) :
    ∃ a : F, a - b ∈ sampleShift q (Q484.Upper.nodeRing F) A ∧
      ‖rawVector a A - ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ a‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  refine discSampleBound i hi q t (Q484.Upper.nodeRing F) A good hgood hconj
    P R B C D cost hp hr hsmall hcost (fun N _ => Q484.Upper.nodeRing_mem F N)
    cover ?_ coord hc X Y site hd0 hd1 he bad budget b
  exact Q484.Quant.matrix_sample_disc_cost hm hL hfield q t htpos M A
    (fun j l => (j.1 l, j.2 l)) (fun j => hM j.1 j.2) G hG clears hprice

end Q484.JointCrystal
