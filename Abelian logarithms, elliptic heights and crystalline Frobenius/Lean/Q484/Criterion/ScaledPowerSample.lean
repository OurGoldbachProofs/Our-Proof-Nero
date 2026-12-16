import Q484.Criterion.PowerSample
import Q484.Tensor.ScaledEndpoint

namespace Q484.Criterion

open NumberField Module Q484.Readout Q484.Tensor Q484.Smooth

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sample condition in assemble_path_lifts for the corrected tensor.
All embeddings enter the trace once. -/
theorem scaledPowerSample {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ) (rings : Ideal (RingOfIntegers F) → Subring F)
    (ht : 0 < t) (d : F) (M : Matrix U V F)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (incl : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ y : RingOfIntegers F,
      algebraMap (RingOfIntegers F) F y ∈ rings M)
    (cover : DiscCover F)
    (hsingle : ∀ h : ∃ j : U × V, (d • M) j.1 j.2 ≠ 0,
      Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (FractionalIdeal.absNorm (shiftFraction 0 (fun j : U × V => (d • M) j.1 j.2) h) : ℝ) /
        (finrank ℚ F : ℝ)) ≤ cost)
    (coord : U → V → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ ((d • M) r c) = coord r c (X σ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ Finset.univ.filter good, ‖X i - Y i‖ ≤ δ)
    (bad : (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ i ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) (b : F) :
    let A := d ^ t • (fun j : (Fin t → U) × (Fin t → V) => pathTensor M j.1 j.2)
    ∃ a : F, a - b ∈ sampleShift q rings A ∧
      ‖rawVector a A - ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) := by
  intro A
  have ha : A = (fun j : (Fin t → U) × (Fin t → V) =>
      ∏ k, (d • M) (j.1 k) (j.2 k)) := by
    funext j
    simp [A, pathTensor, Matrix.smul_apply, Finset.prod_mul_distrib]
  rw [ha]
  exact powerSample i hi q t rings ht (fun j : U × V => (d • M) j.1 j.2)
    good hgood hconj P R B C D cost hp hr hsmall hcost incl cover hsingle
    coord hc X Y site hd0 hd1 he bad budget b

/-- A cleared weighted endpoint evaluates to the scaled one-site matrix.
This supplies the matrix argument of scaledPowerSample at a polynomial node. -/
theorem scaledNodeMatrix {W H Z : Type} (d : F) (s : Finset W) (w : W → F)
    (c : Matrix U V F) (letters : W → List H)
    (op : H → Matrix U U (MvPolynomial Z F)) (E : W → Matrix U V F)
    (L : List (Matrix U U (MvPolynomial Z F))) (x : Z → F) :
    (L.prod * weightedWords s (fun k => MvPolynomial.C (w k))
      ((d • c).map MvPolynomial.C) letters op
      (fun k => (d • E k).map MvPolynomial.C)).map (MvPolynomial.eval x) =
    d • (L.prod * weightedWords s (fun k => MvPolynomial.C (w k))
      (c.map MvPolynomial.C) letters op
      (fun k => (E k).map MvPolynomial.C)).map (MvPolynomial.eval x) := by
  ext r v
  simpa only [pathTensor, Matrix.of_apply, Fin.prod_univ_one, pow_one,
    Matrix.smul_apply, smul_eq_mul] using
    scale_sampled_endpoint d s w c letters op E L x (t := 1) (fun _ => r) (fun _ => v)

end Q484.Criterion
