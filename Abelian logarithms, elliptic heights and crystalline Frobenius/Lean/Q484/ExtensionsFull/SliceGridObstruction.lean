import Q484.ExtensionsFull.GridObstruction
import Q484.ExtensionsFull.SliceReceiver
namespace Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

theorem sliceGridObstruction {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    {Γ : Type*} (plane : PlanarInput Γ) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∀ power : ℕ, ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := Q484.Scales.precision α (M j) (D j)
    let radius := smoothR (M j)
    let cap := (2:ℝ)^(M j ^ power)
    let err := (2:ℝ)^(-(scale * radius^exponent))
    ∀ (F V : Type) [Field F] [NumberField F] [Fintype V] [DecidableEq V] (size d : ℕ) (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hL : (Fintype.card (V → Fin size):ℝ) ≤ (2:ℝ)^(A*u))

    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F)))
    (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (K v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hw₀ : (D j:ℝ)^(-α) / 2 ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (X : Type) [Fintype X] [DecidableEq X]
    (ops : Fin (m*ℓ) × Bool → Matrix X X F)
    (out : Matrix (sliceEndpoint n m N ℓ) X F) (input : Matrix X (sliceEndpoint n m N ℓ) F),
    let original := Matrix.of fun r s => readMatrix (sliceMatrix ops word out input) (r,s)
    ∀
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (n₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ n₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ n₀)
    (hOrig : n₀ ≤ (M j:ℝ) * radius^C)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (reps : Ideal (𝓞 F) → (V → Fin size) → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (shift : Ideal (𝓞 F) → Fin (m*ℓ) × Bool → Matrix X X (MvPolynomial V F))
    (grid : Ideal (𝓞 F) → V → Fin size → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hsize : t*((m*ℓ+2)*d) < size)
    (degree : ∀ v ∈ places, ∀ a i j, (shift v a i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (H B δ : ↥places → ℝ)
    (hH₁ : ∀ v, 1 ≤ H v) (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 ≤ δ v) (hd₁ : ∀ v, δ v ≤ 1)
    (ho : ∀ v i j, ‖embed v (out i j)‖ ≤ H v) (hi : ∀ v i j, ‖embed v (input i j)‖ ≤ H v)
    (hm : ∀ v a i j, ‖embed v (ops a i j)‖ ≤ B v)
    (heval : ∀ v a i j, ‖embed v (ops a i j) -
      MvPolynomial.eval (x v) (MvPolynomial.map (embed v) (shift v.val a i j))‖ ≤ δ v)
    (hbudget : ∀ v, H v * (δ v * B v ^ (m*ℓ) * H v) *
      (H v * (B v ^ (m*ℓ) * H v)) ^ t ≤ (2:ℝ)^(-scale)),
    let poly := fun v => sliceMatrix (shift v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
    let samples := fun v (i : V → Fin size) =>
      (poly v).map (MvPolynomial.eval (fun a => (grid v a (i a) : F)))
    ∀
    (sampleHeight : ℝ)
    (den : ↥places → (V → Fin size) → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (readMatrix (samples v.val i) (r,s)))
    (height : ∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix (samples v.val i) (r,s))‖) ≤ sampleHeight)
    (hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ sampleHeight)
    (hSample : sampleHeight ≤ scale * radius^E)
    (localModel : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      ∃ H I A ρ : ℕ, (0 < A ∧ 0 < I ∧ 0 < H ∧
      logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + 1/(U:ℝ)^201 ∧
      7 + 600 * logb 2 U ≤ ((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H ∧
      (ρ:ℝ) / ((A:ℝ)*I*H) ≤ ((U:ℝ)^500)⁻¹) ∧
        RawModel (Fin H) (Fin I) n m N ℓ A ρ cap err ((samples v i).map σ)), False := by
  obtain ⟨exponent,he,run⟩ := gridObstruction h hk ha p e C E A η hE hη plane
  refine ⟨exponent,he,fun power => ?_⟩
  filter_upwards [run power] with j hj
  intro U u t scale radius cap err F V _ _ _ _ size d m n N ℓ hfield hL hdim0 hwidth fw
    places hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    X _ _ ops out input original origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀
    approx reps hsep hweight shift grid hinj hsize degree x H B δ hH₁ hB hd hd₁ ho hi hm heval
    hbudget poly samples sampleHeight den hneD clear height hH hSample localModel
  have hrec (v : ↥places) := sliceReceiver (embed v) (x v) ops (shift v.val) out input
    (zero_le_one.trans (hH₁ v)) (hB v) (hd v) ((hd₁ v).trans (hB v)) (ho v) (hi v) (hm v)
    (heval v) (degree v.val v.property)
  refine hj F V size ((m*ℓ+2)*d) m n N ℓ hfield hL hdim0 hwidth fw places hs K embed hdense
    (fun _ => IsUltrametricDist.norm_add_le_max) prime hprime compat hn0 hover hnorm hint hunit w
    hw₀ hweight₀ original origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx
    reps hsep hweight poly grid hinj hsize ?_ x (fun v => H v * (B v ^ (m*ℓ) * H v))
    (fun v => H v * (δ v * B v ^ (m*ℓ) * H v)) ?_ ?_ ?_ ?_ ?_ hbudget
    sampleHeight den hneD clear height hH hSample localModel
  · intro v hv r s
    exact (hrec ⟨v,hv⟩ _ _).1
  · intro v
    exact one_le_mul_of_one_le_of_one_le (hH₁ v)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hB v)) (hH₁ v))
  · intro v
    have hh := zero_le_one.trans (hH₁ v)
    have hb := zero_le_one.trans (hB v)
    have hδ := hd v
    positivity
  · intro v
    have hh := zero_le_one.trans (hH₁ v)
    have hb := zero_le_one.trans (hB v)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg hb _) (hd₁ v)) hh) hh
  · intro v r s
    exact (hrec v _ _).2.1
  · intro v r s
    exact (hrec v _ _).2.2

#print axioms sliceGridObstruction
end Q484.ExtensionsFull
