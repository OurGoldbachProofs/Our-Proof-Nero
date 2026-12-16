import Q484.Tensor.SliceSelect

namespace Q484.Tensor
open NumberField Module Q484.Readout Q484.Smooth Q484.Criterion MvPolynomial

variable {W Z I J F V H : Type} [Fintype I] [DecidableEq I] [Field F] [NumberField F]
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem gridSliceEval (poly : Z → Matrix I I (MvPolynomial V F)) (words : W → List Z)
    (out : Matrix J I F) (input : Matrix I J F) (x : V → F) :
    (sliceMatrix poly words (out.map C) (input.map C)).map (eval x) =
      sliceMatrix (fun z => (poly z).map (eval x)) words out input := by
  rw [sliceMatrix_map]
  congr 1 <;> ext i j : 1 <;> simp

set_option maxHeartbeats 1200000 in
theorem gridSelect {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ)
    (rings : Ideal (𝓞 F) → Subring F) (ht : 0 < t)
    (s : Finset (Ideal (𝓞 F))) (G : Ideal (𝓞 F))
    (poly : Ideal (𝓞 F) → Z → Matrix I I (MvPolynomial V F))
    (grid : Ideal (𝓞 F) → V → H → F) (words : W → List Z)
    (out : Matrix J I F) (input : Matrix I J F)
    (den : Ideal (𝓞 F) → Ideal (𝓞 F)) (hden : ∀ v ∈ s, den v ≠ ⊥) (n : ℕ)
    (hlen : ∀ w, (words w).length ≤ n)
    (hop : ∀ v ∈ s, ∀ k : V → H, ∀ z r c,
      IdealClears (den v) (eval (fun u => grid v u (k u)) (poly v z r c)))
    (hout : ∀ v ∈ s, ∀ r c, IdealClears (den v) (out r c))
    (hin : ∀ v ∈ s, ∀ r c, IdealClears (den v) (input r c))
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C₁ D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C₁) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (incl : ∀ M : Ideal (𝓞 F), M.IsMaximal → ∀ y : 𝓞 F, algebraMap (𝓞 F) F y ∈ rings M)
    (cover : DiscCover F)
    (hbudget : ∀ v ∈ s, Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (Ideal.absNorm (den v ^ (n+2)) : ℝ) / (finrank ℚ F : ℝ)) ≤ cost)
    (coord : W × J → J → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : 𝓞 F → Ideal (𝓞 F) → (V → H) → (F →ₐ[ℚ] ℂ) → E)
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1) :
    let M := fun (v : Ideal (𝓞 F)) (k : V → H) =>
      (sliceMatrix (poly v) words (out.map C) (input.map C)).map
        (eval (fun u => grid v u (k u)))
    let T := fun v k (j : (Fin t → W × J) × (Fin t → J)) => pathTensor (M v k) j.1 j.2
    let small := fun a : 𝓞 F => ∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤
      3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    let valid := fun a v k z =>
      ‖rawVector z ((algebraMap (𝓞 F) F a)^t • T v k) -
        ∑ σ ∈ Finset.univ.filter good, σ z • sampleTensorFrob coord t (Y a v k σ)‖ ≤
        (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
        (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C₁ + 2) + 2 * P * R ^ (B - 1))
    (∀ a ∈ G, a ≠ 0 → small a → ∀ v ∈ s, ∀ k,
      (∀ (σ : F →ₐ[ℚ] ℂ) r c,
        σ ((algebraMap (𝓞 F) F a • M v k) r c) = coord r c (X a v k σ)) ∧
      (∀ σ ∈ Finset.univ.filter good, ‖X a v k σ - Y a v k σ‖ ≤ δ) ∧
      (∑ σ ∈ Finset.univ.filter (fun j => ¬ good j),
        Real.sqrt (Fintype.card ((Fin t → W × J) × (Fin t → J))) * ‖X a v k σ‖ ^ t) ≤
        (2 : ℝ) ^ (P * R ^ (B - 1)) ∧
      (∑ σ ∈ Finset.univ.filter good,
        Real.sqrt (Fintype.card ((Fin t → W × J) × (Fin t → J))) *
          (t * δ * (‖X a v k σ‖ + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) →
    ∀ a ∈ G, a ≠ 0 → small a → ∀ v ∈ s, ∀ k, ∀ b : F, ∃ z,
      z - b ∈ sampleShift q rings ((algebraMap (𝓞 F) F a)^t • T v k) ∧ valid a v k z := by
  intro M T small valid models a ha hne hsmallA v hv k b
  obtain ⟨site, he, bad, budget⟩ := models a ha hne hsmallA v hv k
  have eqM := gridSliceEval (poly v) words out input (fun u => grid v u (k u))
  change M v k = _ at eqM
  rw [eqM] at site
  dsimp only [valid, T]
  rw [eqM]
  exact sliceSelect i hi q t rings ht a
    (fun z => (poly v z).map (eval (fun u => grid v u (k u))))
    words out input (den v) (hden v hv) n hlen
    (hop v hv k) (hout v hv) (hin v hv) good hgood hconj P R B C₁ D cost hp hr
    hsmall hcost incl cover (hbudget v hv) coord hc (X a v k) (Y a v k)
    site hd0 hd1 he bad budget b

end Q484.Tensor
