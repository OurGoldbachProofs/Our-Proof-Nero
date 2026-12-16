import Q484.TraceFull.Fit
import Q484.TraceFull.OriginalPrime
import Q484.TraceFull.OriginalFrob
import Q484.TraceFull.Joint

namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division IsDedekindDomain
open Q484.Smooth Q484.Local
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

set_option maxHeartbeats 4000000 in
theorem onePlaceTrace (fw : Q484.Local.complexBallApproximation F)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (T : Ideal (𝓞 F) → L → ((Fin t → U) × (Fin t → V)) → F)
    (P R B C : ℝ) (hp : 0 < P) (hr : 8 ≤ R) (hC : 0 ≤ C)
    (hq : (q : ℝ) ≤ 2 * P / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v j, ‖embed v (A j) - ∑ i, coeff v i * embed v (T v.val i j)‖ ≤
      (2 : ℝ) ^ (-P))
    (p : ℕ) [Fact p.Prime] (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hp0 : Real.logb 2 p ≤ P / 3)
    (hw : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix U V F) (hA : ∀ j, A j = ∏ k, original (j.1 k) (j.2 k))
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (H₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (budget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H₀ ≤ w * (P / 3 - Real.logb 2 p))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (target : Matrix U V ℝ) (reference : ((Fin t → U) × (Fin t → V)) → ℝ)
    (href : ∀ j, reference j = ∏ k, target (j.1 k) (j.2 k))
    (hentry : ∀ r s, ‖(target r s : ℂ)‖ ≤ 1)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ (U × V)) (hz₀ : ∀ i j, Z₀ (i,j) = (target i j : ℂ))
    (u a₀ : ℝ) (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (1 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H₀) ^ t) ≤ a₀)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (sample : ↥places → L → Matrix U V F) (H : ℝ)
    (den : ↥places → L → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (sample v i r s))
    (height : ∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i r s)‖) ≤ H)
    (hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ H)
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, sample v i (r k) (s k))
    (cost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * H ≤ P * R ^ (B - 1))
    (coord : U → V → Z →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ (v : ↥places) i (σ : F →ₐ[ℚ] ℂ) r s,
      coord r s (X v.val i σ) = σ (sample v i r s))
    (frobenius : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ =
      ‖(WithLp.toLp 2 (fun j : U × V => coord j.1 j.2 (X v i σ)) :
        EuclideanSpace ℂ (U × V))‖)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) +
      (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H) ≤ P * R ^ (B - 1))
    (a : ℝ) (hn : (places.card : ℝ) * Fintype.card L ≤ (2 : ℝ) ^ a)
    (hsz : a + 1 + u ^ 390 ≤ P * R ^ B / 2)
    (D : ℝ) (hD : B + C + 3 < D)
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (he : ∀ v ∈ places, ∀ i σ, good v i σ →
      ‖X v i σ - Y v i σ‖ ≤ (2 : ℝ) ^ (-(P * R ^ D))) :
    TraceConclusion q t places P R B C u a₀ good coord Y reference := by
  have log2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  obtain ⟨e,b,hb,hP,hbudget⟩ := original_prime_data p q t places hs hn0 hover K embed
    hnorm P (H₀ * Real.log 2) w hp0 hw (by simpa only [mul_div_cancel_right₀ _ log2] using budget)
  obtain ⟨env,hmax⟩ := joint_sample original origDen hne0 clear0 H₀ height0 hH₀ X₀ hx₀
  obtain ⟨hreal,hsize₀⟩ := original_frob t original A hA σ₀ target reference href hentry
    X₀ hx₀ Z₀ hz₀ (B := 1 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H₀)
    (by exact le_add_of_nonneg_right (by positivity)) (by positivity)
    (fun σ => (hmax σ).trans (le_add_of_nonneg_left zero_le_one)) approx
  obtain ⟨ξ,hξ,hout,horig⟩ := original_select fw q t places e hs hn0 K embed hint hunit
    b hb P hP original A hA env hbudget σ₀ hne reference hreal hsize₀
  have samp (v : ↥places) (i : L) := joint_sample (sample v i) (den v i) (hneD v i)
    (clear v i) H (height v i) (hH v i)
    (fun σ => WithLp.toLp 2 (fun j : U × V => coord j.1 j.2 (X v.val i σ))) (site v i)
  refine weightedFit fw q t places hs K embed hdense ultra prime hprime compat A T P R B C
    hp hr hC hq htwo coeff hfit reference a₀ ξ hξ hout (horig.trans charge) good hconj hweight
    sample (fun _ _ => H * Real.log 2) (fun v i => (samp v i).1) ht
    (fun _ _ => by simpa only [mul_div_cancel_right₀ _ log2] using cost) coord hc X site
    (Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H) (by positivity) ?_ hsize
    u a hn hsz D hD Y he
  intro v hv i σ
  rw [frobenius v hv i σ]
  exact (samp ⟨v,hv⟩ i).2 σ

#print axioms onePlaceTrace
end Q484.TraceFull

