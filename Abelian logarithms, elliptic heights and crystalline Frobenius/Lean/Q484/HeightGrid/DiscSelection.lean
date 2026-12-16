import Q484.HeightGrid.Residual
import Q484.Criterion.DiscSampleBound
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
open NumberField Module Q484.Readout

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/- The sample condition in assemble_path_lifts for the corrected tensor.
All embeddings enter the trace once. -/
set_option maxHeartbeats 1000000 in
theorem marked_disc_sample {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ) (rings : Ideal (RingOfIntegers F) → Subring F)
    (d : ℕ) (poly : U → V → Word I J r → MvPolynomial (MarkParam I J) F)
    (node : MarkParam I J → Fin (t*d+1))
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (incl : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ y : RingOfIntegers F,
      algebraMap (RingOfIntegers F) F y ∈ rings M)
    (cover : DiscCover F)
    (hdisc : ∀ ht : ∃ j, markedPaths row col r f a t d poly node j ≠ 0, discCost (shiftFraction q (markedPaths row col r f a t d poly node) ht) ≤ cost)
    (coord : U → V → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) u v,
      σ (eval (fun i => gridNode F (node i)) (contract row col r f a (poly u v))) = coord u v (X σ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ Finset.univ.filter good, ‖X i - Y i‖ ≤ δ)
    (bad : (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ i ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) (b : F) :
    ∃ z : F, z - b ∈ sampleShift q rings (markedPaths row col r f a t d poly node) ∧
      ‖rawVector z (markedPaths row col r f a t d poly node) - ∑ σ ∈ Finset.univ.filter good, σ z • sampleTensorFrob coord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ z‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  refine discSampleBound i hi q t rings (markedPaths row col r f a t d poly node) good hgood hconj
    P R B C D cost hp hr hsmall hcost incl cover hdisc coord hc X Y ?_ hd0 hd1 he bad budget b
  intro σ l c
  unfold markedPaths
  rw [map_prod]
  exact Finset.prod_congr rfl (fun k _ => site σ (l k) (c k))

end Q484.HeightGrid
