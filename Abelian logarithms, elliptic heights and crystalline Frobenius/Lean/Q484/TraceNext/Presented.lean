import Q484.TraceNext.PaperCompression
import Q484.TraceNext.Application
namespace Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

/-- A raw presentation of a sample, expressed by its elimination rule.
The indices of the conclusion are those of the concrete slice. -/
def Presented (k₁ d r m : ℕ) (D η E z initial : ℝ)
    (target : Option ℝ) (power : ℕ) (K C : ℝ)
    {H b N₀ s₀ : ℕ} (sample₀ : SliceArray H b N₀ s₀ ℂ) : Prop :=
  ∀ result : ∀ {n b N s : ℕ}, SliceArray n b N s ℂ → Prop,
  (    let R₁ := smoothR m
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let J₀ := jetOrder m
    let N := m^k₁
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    ∀ {Ξ G : Type} [Group G] [Fintype G] [DecidableEq G] [NeZero N] [Nonempty β]
    (S : AddSubgroup ((α → Fin d) → ZMod N))
    (s : Ξ → ℤ),
    let P := (m:ℝ)*D^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let cap := (2:ℝ)^(Q*R₁^z)
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (Z : Ξ → Matrix X X ℂ)
    (hindex : S.index = m)
    (letter : Ξ → Matrix (((P₁ → ZMod N) × W₀) × I₁) (((P₁ → ZMod N) × W₀) × I₁) ℂ ⊕ Finset (Fin k))
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ)
    (W : Submodule ℚ ((α → Fin d) → ℚ)) (hw : satisfies S D η W)
    (hdist : Metric.infDist (WithLp.toLp 2 (globalFullTransform M₀ h))
      (complexSpace W : Set (EuclideanSpace ℂ (α → Fin d))) ≤ x)
    (hdir : ∀ g, ‖h g‖ ≤ (m:ℝ)^power)
    (hM : ∀ t j l, ‖M₀ t j l‖ ≤ (m:ℝ)^power)
    (hD : ∀ t j l, ‖D' t j l‖ ≤ (m:ℝ)^power)
    (e : Fin k ≃ α × β × Fin d) (B : ℕ) (hB : 1 ≤ B)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (enum : Fin n ≃ (α → Fin d))
    (hside : (B:ℝ) ≤ P*R₁^C)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    {Cell : Type} (cell : W₀ × I₁ → Cell)
    (mat : Ξ → Matrix (W₀ × I₁) (W₀ × I₁) ℂ)
    (hdiam : ∀ p q, cell p = cell q → ∀ j,
      (jetFrequency e p j - jetFrequency e q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell i = cell j)
    (hmat : ∀ l i j, ‖mat l i j‖ ≤ 2^(P*R₁^C))
    (hletter : ∀ l f, letter l = Sum.inl f → f = boxRegister (P₁ → ZMod N) (mat l))
    (left :
      let U := globalBlocksC Y₁ (multiJointC T₁ (fun r : α × β =>
        simplexSampleU (RingHom.id ℂ) (χ r) J₀ (M₀ r.1) (qG r)))
      let V₀ := globalBlocksD Y₁ (multiJointD T₁ (fun r : α × β =>
        simplexSampleD (RingHom.id ℂ) (χ r) J₀ (D' r.1) (qG r)))
      ∀ l f, letter l = Sum.inl f →
      let g := (jetBoxEquiv qG hqG e J₀).symm
      ∃ Z₀ L E₀ : Matrix (W₀ × I₁) (W₀ × I₁) ℂ, Z l = U * registerShift T₁
        (registerShift Y₁ (Z₀.submatrix g g)) * V₀ ∧ Z₀ - mat l = L + E₀ ∧
      (L.rank:ℝ) ≤ K*(R₁^30)⁻¹*Fintype.card (W₀ × I₁) ∧
      ∀ p j, ‖E₀ p j‖ ≤ (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4)))))
    (right : ∀ l mask, letter l = Sum.inr mask →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      Z l = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l) qG x.val)),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    ∀ (sample : SliceArray H₀ total N steps ℂ)
    (terms : Fin (total*steps) × Bool → List (ℂ × List Ξ))
    (corr : Fin (total*steps) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H₀ total N steps) X ℂ)
    (input : Matrix X (sliceEndpoint H₀ total N steps) ℂ)
    (read : sample = sliceMatrix (fun t => station Z (terms t) + corr t) word out input)
    (hterms : ∀ t, ((terms t).length : ℝ) ≤ 3 * R₁)
    (hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ r)
    (hcoef : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ cap)
    (hc : ∀ t x y, ‖corr t x y‖ ≤ cap)
    (ho : ∀ x y, ‖out x y‖ ≤ cap) (hi : ∀ x y, ‖input x y‖ ≤ cap)
    (hZ : ∀ l x y, ‖Z l x y‖ ≤ cap)
    (hcorr : ∀ t, ((corr t).rank : ℝ) ≤ initial * Fintype.card X),
    result sample) → result sample₀

/-- Exclusion of the first alternative at the specified level. -/
def rawComplexExcluded (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ)
    (e : ℕ) (C : ℝ) (d len power : ℕ) (η₀ E₀ z K₀ C₀ : ℝ) (initial : ℕ → ℝ) (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let radius := smoothR (M j)
    ∀ (F : Type) [Field F] [NumberField F] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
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
    (hOrig : H ≤ (M j:ℝ) * radius^C) (hw₀ : (D j:ℝ)^(-α) ≤ w)
    (node : ∀ σ ∈ reps, Presented k d len (M j) (D j) η₀ E₀ z (initial j)
      none power K₀ C₀ (samples.map σ)), False

/-- Exclusion of the second alternative, allowing the smaller complex
sets of Section 3.5 separately for each sample. -/
def rawFiniteExcluded (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
    (e : ℕ) (C E A η exponent : ℝ) (d len power : ℕ) (η₀ E₀ z K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * (D j:ℝ) ^ (2*α)
    let radius := smoothR (M j)
    ∀ (F L : Type) [Field F] [NumberField F] [Fintype L] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hL : (Fintype.card L:ℝ) ≤ (2:ℝ)^(A*u))
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F)))
    (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (originPower : ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) → F)
    (T : Ideal (𝓞 F) → L → ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) → F)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v j, ‖embed v (originPower j) - ∑ i, coeff v i * embed v (T v.val i j)‖ ≤
      (2 : ℝ) ^ (-scale))
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hw₀ : (D j:ℝ)^(-α) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Fin 3 → Fin (m*ℓ) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))) F) (hA : ∀ j, originPower j = ∏ k, original (j.1 k) (j.2 k))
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
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (samples : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleHeight : ℝ)
    (den : ↥places → L → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (readMatrix (samples v.val i) (r,s)))
    (height : ∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix (samples v.val i) (r,s))‖) ≤ sampleHeight)
    (hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ sampleHeight)
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, readMatrix (samples v.val i) (r k,s k))
    (hSample : sampleHeight ≤ scale * radius^E)
    (node : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      Presented k d len (M j) (D j) η₀ E₀ z (initial j)
        (some exponent) power K₀ C₀ ((samples v i).map σ)), False

theorem arithmeticFromPresentations {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (len power : ℕ) (η₀ E₀ z c K₀ C₀ : ℝ) (initial : ℕ → ℝ),
    0 < η₀ → 41 ≤ z → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    (∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) →
    ∀ᶠ j in atTop,
    rawComplexExcluded M D k (exponent d k) e C d len power η₀ E₀ z K₀ C₀ initial j ∧
    rawFiniteExcluded M D k (exponent d k) p e C E A η accuracy d len power η₀ E₀ z K₀ C₀ initial j := by
  have hk₀ : 0 < k := by omega
  have ha : 0 < exponent d k := by unfold exponent; positivity
  have ha1 : exponent d k ≤ 1 := by
    unfold exponent
    rw [div_le_iff₀ (by positivity), one_mul]
    · have hd₀ : (1:ℝ) ≤ ((d^k:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ d^k from Nat.one_le_pow k d hdim)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hd₀)
        (by exact_mod_cast (show 1 ≤ k by omega))
  obtain ⟨accuracy,hpos,hboth⟩ := arithtrace_selected hm hd hr hl hk₀ ha ha1 p e C E A η
    hE hη targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit
  obtain ⟨δ,f,g,hδ,hf,hg,run⟩ :=
    paperCompression (r := len) hm hd hr hl hk hdim hη₀ hz hE₀ hc hzc initial hinit
  filter_upwards [hboth 11 δ f g (dimensionCast (U := fun i => auxU k (M i)) hδ).1
    (dimensionCast (U := fun i => auxU k (M i)) hf).2 hg,
    run none power K₀ C₀ hC₀, run (some accuracy) power K₀ C₀ hC₀]
    with j hj hcomplex hfinite
  let result := fun (t : Option ℝ) {n m N s : ℕ} (u : SliceArray n m N s ℂ) =>
    AtAccuracy (auxU k (M j)) (M j) (δ j) (f j) (g j) ((M j:ℝ)*(D j)^(2*exponent d k))
      (smoothR (M j)) t u
  constructor
  · unfold rawComplexExcluded
    intro U u radius F _ _ m n N ℓ hfield hdim0 hwidth fw samples G hG
      clear H height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw hOrig hw₀ node
    exact hj.1 F m n N ℓ hfield hdim0 hwidth fw samples G hG clear H height hH
      σ₀ hne X hx Z hz approx reps hsep hbad w hw hOrig hw₀
      (fun σ hσ => Compressed.entry (node σ hσ (result none) hcomplex))
  · unfold rawFiniteExcluded
    intro U u t scale radius F L _ _ _ m n N ℓ hfield hL hdim0 hwidth fw places
      hs K _ embed hdense ultra prime hprime compat originPower T coeff hfit hn0 hover hnorm hint
      hunit w hw₀ hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀
      Z₀ hz₀ approx reps hsep hweight samples sampleHeight den hneD clear height hH ht hSample node
    exact hj.2 F L m n N ℓ hfield hL hdim0 hwidth fw places hs K embed hdense ultra
      prime hprime compat originPower T coeff hfit hn0 hover hnorm hint hunit w hw₀ hweight₀
      original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx
      reps hsep hweight samples sampleHeight den hneD clear height hH ht hSample
      (fun v hv i σ hσ => Compressed.entry (node v hv i σ hσ (result (some accuracy)) hfinite))

#print axioms arithmeticFromPresentations
end Q484.TraceNext
