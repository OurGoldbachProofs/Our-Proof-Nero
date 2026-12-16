import Q484.TraceComplex.Multiplier
import Q484.TraceComplex.Divisible
import Q484.TraceComplex.Combine
import Q484.TraceComplex.Error
import Q484.TraceComplex.Split
import Q484.TraceComplex.Coordinates
import Q484.ExtensionsFull.Representatives

namespace Q484.TraceComplex
open Q484.Quant Q484.TraceFull Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth
open Q484.ExtensionsFull Q484.Readout Real
open scoped Classical NumberField

variable {F : Type} [Field F] [NumberField F] {n m N ℓ : ℕ}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem complexTrace (fw : Q484.Local.complexBallApproximation F)
    (q t : ℕ) (scale radius u a₀ : ℝ) (hp : 0 ≤ scale) (hr : 8 ≤ radius)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (readMatrix samples (i,j))) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ H)
    (hH : normalizedLogNorm G / Real.log 2 ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hx : ∀ σ i j, X σ (i,j) = σ (readMatrix samples (i,j)))
    (Z : EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hz : ∀ i j, Z (i,j) = stationIdentity i j)
    (approx : ‖X σ₀ - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (hbad : ¬represented reps σ₀)
    (w : ℝ) (hw : w * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ))
    (budget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H ≤ w * (scale / 3))
    (charge : Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        (1 + Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) * (2 : ℝ)^H) ^ t) ≤ a₀)
    (modelCharge : Fintype.card (F →ₐ[ℚ] ℂ) *
      (Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        ((2:ℝ)^(-scale/2) * t * (1 + (2:ℝ)^H)^t)) ≤ (2:ℝ)^(-(u^390))) :
    ∀ Y : (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ,
      (∀ σ, represented reps σ → ∀ a b, ‖σ (samples a b) - Y σ a b‖ ≤ (2:ℝ)^(-scale)) →
      TraceConclusion q t ({⊥} : Finset (Ideal (𝓞 F))) scale radius 0 0 u a₀
        (fun _ (_ : Unit) => represented reps) (stationRead (sliceRead n m N ℓ))
        (fun _ _ σ => sliceVector (Y σ))
        (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
          streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) := by
  intro Y hY
  let M : Matrix (Row m ℓ) (Col n m N ℓ) F := Matrix.of fun i j => readMatrix samples (i,j)
  let d := Fintype.card (sliceData n m N ℓ)
  let A : StationStreams (m*ℓ) d t → F := fun j => ∏ k, M (j.1 k) (j.2 k)
  let target : Matrix (Row m ℓ) (Col n m N ℓ) ℝ := Matrix.of fun i j => (stationIdentity i j).re
  let reference := identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t
  have entry (i j) : (target i j : ℂ) = stationIdentity i j := by
    simp only [target,Matrix.of_apply,stationIdentity]
    split <;> simp
  have hentry (i j) : ‖(target i j : ℂ)‖ ≤ 1 := by
    rw [entry,stationIdentity]
    split <;> simp
  have href (j : StationStreams (m*ℓ) d t) : reference j = ∏ k, target (j.1 k) (j.2 k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    simpa only [reference,Function.comp_apply,entry] using stream_identity_prod j
  have weight : w * (Module.finrank ℚ F : ℝ) ≤ ((Finset.univ.filter (represented reps)).card : ℝ) := by
    rw [represented_card reps hsep,Nat.cast_mul,Nat.cast_ofNat]
    exact hw
  obtain ⟨ξ,hξ,hgood,hout⟩ := complexMultiplier fw q t G hG σ₀ (represented reps)
    (represented_stable reps) hbad scale H w hp hH weight budget
  have hsize := (joint_sample M G hG clear H height hH X hx).2
  obtain ⟨hreal,hpower⟩ := original_frob t M A (fun _ => rfl) σ₀ target reference href hentry
    X hx Z (fun i j => (hz i j).trans (entry i j).symm)
    (B := 1 + Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) * (2:ℝ)^H)
    (by exact le_add_of_nonneg_right (by positivity)) (by positivity)
    (fun σ => (hsize σ).trans (le_add_of_nonneg_left zero_le_one)) approx
  have hs := split_trace ξ A σ₀ hne (represented reps) (represented_stable reps) hbad q hout hpower
  let S := Finset.univ.filter (represented reps)
  have he := modelErrorFilter t S (fun σ i j => σ (M i j))
    (fun σ i j => stationRead (sliceRead n m N ℓ) i j (sliceVector (Y σ)))
    (fun σ => σ ξ) hp (fun σ hσ => hgood σ (Finset.mem_filter.mp hσ).2)
    (fun σ _ i j => archEntry hG (height σ i j))
    (fun σ hσ => station_entry_error samples σ (Y σ) (hY σ (Finset.mem_filter.mp hσ).2))
    (embeddedArray A) (fun σ => sampleTensorFrob (stationRead (sliceRead n m N ℓ)) t (sliceVector (Y σ)))
    (fun σ _ j => by change σ (∏ k, M (j.1 k) (j.2 k)) = _; rw [map_prod])
    (fun _ _ _ => rfl)
  let T := fun j => (Algebra.trace ℚ F (ξ * A j) : ℝ)
  refine ⟨fun _ _ => -ξ, T, ?_, traceDivisible q t M G clear ξ hξ, ?_⟩
  · intro _ _ _ σ hσ
    rw [map_neg,norm_neg]
    refine (hgood σ (Finset.mem_filter.mp hσ).2).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact (div_le_self hp (by norm_num : (1:ℝ) ≤ 3)).trans
      (le_mul_of_one_le_right hp (Real.one_le_rpow (by linarith) (by norm_num)))
  · intro rounded
    rw [← traceRaw] at hs
    have h := combineTrace reference T rounded _ _ _ hreal hs (he.trans modelCharge)
    simp only [Finset.sum_singleton,Fintype.sum_unique,map_neg,neg_smul,Finset.sum_neg_distrib]
    exact h.trans (add_le_add (add_le_add charge le_rfl) le_rfl)

#print axioms complexTrace
end Q484.TraceComplex
