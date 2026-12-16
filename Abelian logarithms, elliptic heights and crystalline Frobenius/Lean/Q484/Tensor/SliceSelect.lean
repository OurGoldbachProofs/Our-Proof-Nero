import Q484.Tensor.SliceMatrix
import Q484.Tensor.ActualCost

namespace Q484.Tensor
open NumberField Module Q484.Readout Q484.Smooth Q484.Criterion

variable {W Z I J F : Type} [Fintype I] [DecidableEq I] [Field F] [NumberField F]

theorem sliceMatrix_clear (ops : Z → Matrix I I F) (words : W → List Z)
    (out : Matrix J I F) (input : Matrix I J F) (G : Ideal (𝓞 F)) (n : ℕ)
    (hlen : ∀ w, (words w).length ≤ n)
    (hop : ∀ z i j, IdealClears G (ops z i j))
    (hout : ∀ i j, IdealClears G (out i j)) (hin : ∀ i j, IdealClears G (input i j))
    (p : W × J) (j : J) :
    IdealClears (G ^ (n+2)) (sliceMatrix ops words out input p j) := by
  rw [sliceMatrix, Matrix.of_apply, Matrix.mul_apply, pow_succ']
  refine IdealClears.sum fun k _ => (hout p.2 k).mul ?_
  have h := pathEntry_clear (fun _ : Unit => G) {()} input j ((words p.1).map ops) k
    (n+1) (by simpa using hlen p.1) (fun b => ⟨(), by simp, hin b j⟩)
    (by
      intro M hM b d
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hM
      exact ⟨(), by simp, hop z b d⟩)
  simpa only [Finset.prod_singleton] using h

variable [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem sliceSelect {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ)
    (rings : Ideal (𝓞 F) → Subring F) (ht : 0 < t) (a₀ : 𝓞 F)
    (ops : Z → Matrix I I F) (words : W → List Z)
    (out : Matrix J I F) (input : Matrix I J F) (G : Ideal (𝓞 F)) (hG : G ≠ ⊥) (n : ℕ)
    (hlen : ∀ w, (words w).length ≤ n)
    (hop : ∀ z r c, IdealClears G (ops z r c))
    (hout : ∀ r c, IdealClears G (out r c)) (hin : ∀ r c, IdealClears G (input r c))
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (incl : ∀ M : Ideal (𝓞 F), M.IsMaximal → ∀ y : 𝓞 F, algebraMap (𝓞 F) F y ∈ rings M)
    (cover : DiscCover F)
    (hbudget : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (Ideal.absNorm (G ^ (n+2)) : ℝ) / (finrank ℚ F : ℝ)) ≤ cost)
    (coord : W × J → J → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ ((algebraMap (𝓞 F) F a₀ • sliceMatrix ops words out input) r c) = coord r c (X σ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ σ ∈ Finset.univ.filter good, ‖X σ - Y σ‖ ≤ δ)
    (bad : (∑ σ ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → W × J) × (Fin t → J))) * ‖X σ‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ σ ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → W × J) × (Fin t → J))) *
        (t * δ * (‖X σ‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) (b : F) :
    let A := (algebraMap (𝓞 F) F a₀) ^ t • (fun j : (Fin t → W × J) × (Fin t → J) =>
      pathTensor (sliceMatrix ops words out input) j.1 j.2)
    ∃ a : F, a - b ∈ sampleShift q rings A ∧
      ‖rawVector a A - ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) := by
  exact integralScaledPowerSample i hi q t rings ht a₀ (sliceMatrix ops words out input)
    good hgood hconj P R B C D cost hp hr hsmall hcost incl cover
    (actualSingleCost _ (pow_ne_zero _ hG) _
      (sliceMatrix_clear ops words out input G n hlen hop hout hin) q t cost hbudget)
    coord hc X Y site hd0 hd1 he bad budget b

end Q484.Tensor
