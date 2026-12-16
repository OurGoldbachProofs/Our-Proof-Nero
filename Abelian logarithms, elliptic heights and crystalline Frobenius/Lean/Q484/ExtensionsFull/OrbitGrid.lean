import Q484.ExtensionsFull.SliceGridObstruction
import Q484.ExtensionsFull.WaveReceive
import Q484.ExtensionsFull.GridArithmetic
import Q484.ExtensionsFull.UniformLetter
namespace Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.General Q484.Compression
set_option synthInstance.maxSize 8192
theorem orbitGridObstruction {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    {Γ : Type*} (plane : PlanarInput Γ) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∀ Ecore : ℝ, ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := Q484.Scales.precision α (M j) (D j)
    let radius := smoothR (M j)
    let Q := (2:ℝ)^(scale * radius^E)
    let Qcore := (2:ℝ)^(scale * radius^(max E Ecore))
    let tol := (2:ℝ)^(-3*scale*radius^(max E exponent + 2))
    let L := k*(3*2^k)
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
    (Ξ Core Copies Rep : Type) [Fintype Core] [DecidableEq Core]
    [Fintype Copies] [DecidableEq Copies] [Fintype Rep] [DecidableEq Rep]
    (r r₁ bits U₀ M₀ T m₂ : ℕ) (y : ℝ)
    (encode : Fin (m*ℓ) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (realLetters : Ξ → Matrix X X F)
    (letters : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial V F))
    (digitsOf : Fin (m*ℓ) × Bool → ℤ → List Ξ)
    (u₀ : Fin (m*ℓ) × Bool → ℕ → ℤ)
    (weights : Fin (m*ℓ) × Bool → ℕ → F)
    (c : Fin (m*ℓ) × Bool → Matrix X X F)
    (out : Matrix (sliceEndpoint n m N ℓ) X F) (input : Matrix X (sliceEndpoint n m N ℓ) F)
    (hu : ∀ a b, b ∈ waveIndices y → |u₀ a b| ≤ (2:ℤ)^waveBit a * ⌊y^3/2⌋₊)
    (hmem : ∀ a z, ∀ q ∈ digitsOf a z, ∃ l, boundedLetter m₂ l ∧ encode a l = q)
    (hrep : ∀ a z, |z| ≤ (2:ℤ)^waveBit a * ⌊y^3/2⌋₊ →
      ∃ f : Fin k → ℤ, digitsOf a z = (digitLetters m₂ f).map (encode a))
    (hh : WholeHeight bits U₀ M₀ T r weights c out input)
    (hrank : ∀ a (τ : F →+* ℂ), ((c a).map τ).rank ≤ r) (hcost : r ≤ r₁),
    let ops := fun a => (∑ b ∈ waveIndices y, weights a b •
      ((digitsOf a (u₀ a b)).map realLetters).prod) + c a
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
    (grid : Ideal (𝓞 F) → V → Fin size → ℤ) (gridBound : ℝ)
    (hgrid : ∀ v ∈ places, ∀ a b, |(grid v a b : ℝ)| ≤ gridBound)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hsize : t*((m*ℓ+2)*(L*d)) < size)
    (x : ∀ v, V → K v) (H W C₀ B δ : ↥places → ℝ)
    (hH₁ : ∀ v, 1 ≤ H v) (hW : ∀ v, 0 ≤ W v) (hC : ∀ v, 0 ≤ C₀ v)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 ≤ δ v) (hd₁ : ∀ v, δ v ≤ 1)
    (ho : ∀ v i j, ‖embed v (out i j)‖ ≤ H v) (hi : ∀ v i j, ‖embed v (input i j)‖ ≤ H v)
    (hw : ∀ v a b, ‖embed v (weights a b)‖ ≤ W v)
    (hc : ∀ v a i j, ‖embed v (c a i j)‖ ≤ C₀ v)
    (hm : ∀ v a l, boundedLetter m₂ l → ∀ i j, ‖embed v (realLetters (encode a l) i j)‖ ≤ B v)
    (heval : ∀ v a l, boundedLetter m₂ l → ∀ i j, ‖embed v (realLetters (encode a l) i j) -
      MvPolynomial.eval (x v) (MvPolynomial.map (embed v) (letters v.val (encode a l) i j))‖ ≤ δ v),
    let localBound := fun v => max (W v * B v ^ L) (C₀ v)
    let loss := fun v => W v * (δ v * B v ^ L)
    ∀ (hlocal : ∀ v, 1 ≤ localBound v) (hloss : ∀ v, loss v ≤ 1)
    (hbudget : ∀ v, H v * (loss v * localBound v ^ (m*ℓ) * H v) *
      (H v * (localBound v ^ (m*ℓ) * H v)) ^ t ≤ (2:ℝ)^(-scale))
    (mass : ℝ) (hmass : 0 ≤ mass)
    (single : ∀ v ∈ places, ∀ a l, boundedLetter m₂ l → ∀ i j,
      let f := letters v (encode a l) i j
      f.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ f.support, ‖τ (f.coeff e)‖ ≤ mass)
    (R : Ideal (𝓞 F)) (den : ↥places → Ideal (𝓞 F)) (hR : R ≠ ⊥) (hden : ∀ v, den v ≠ ⊥)
    (dw : ∀ a b, IdealClears R (weights a b)) (dc : ∀ a i j, IdealClears (R^2) (c a i j))
    (do₀ : ∀ i j, IdealClears R (out i j)) (di : ∀ i j, IdealClears R (input i j))
    (de : ∀ v a l, boundedLetter m₂ l → ∀ i j e,
      IdealClears (den v) ((letters v.val (encode a l) i j).coeff e)),
    let opBound := (1+(Fintype.card X:ℝ)*mass)^L * (max 1 gridBound)^(L*d)
    let arch := (Fintype.card X:ℝ)^(m*ℓ+1) * (2^M₀ + 2/(2:ℝ)^bits)^2 *
      (((waveIndices y).card:ℝ) * ((1+2/(2:ℝ)^bits) * opBound) +
      (r:ℝ) * (1+2/(2:ℝ)^bits) * (2^(2*U₀+2*M₀+T+1)+2/(2:ℝ)^bits))^(m*ℓ)
    ∀ (hprice : ∀ v, (2*normalizedLogNorm R + (m*ℓ:ℕ) * (2*normalizedLogNorm R +
      normalizedLogNorm ((den v)^L))) / Real.log 2 + Real.logb 2 (max 1 arch) ≤ scale * radius^E)
    (bound B₁ b₁ big : ℝ) (hb : 0 ≤ bound) (hB₁ : 0 ≤ B₁)
    (hbig : 1 ≤ big) (hbig' : opBound + (tol+tol) + (tol+tol) ≤ big)
    (hU : 1 ≤ U) (hwQ : ((waveIndices y).card:ℝ) ≤ Q) (hdim : (Fintype.card X:ℝ) ≤ Q)
    (hrQ : (r:ℝ) ≤ Q) (hbigQ : big ≤ Q)
    (hcQ : (2:ℝ)^(2*U₀+2*M₀+T+1) ≤ Q) (hmQ : (2:ℝ)^M₀ ≤ Q)
    (hlen : L ≤ U) (hUQ : (U:ℝ)+1 ≤ Q) (hsteps : m*ℓ ≤ U)
    (hcore : (Fintype.card Core:ℝ) ≤ Qcore) (hB₁Q : B₁ ≤ Qcore) (hby : bound ≤ (2:ℝ)^(M j^10))
    (fiber : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      OrbitFiber (m₂ := m₂) (fun l => (letters v l).map
        (MvPolynomial.eval (fun a => (grid v a (i a) : F))))
        σ.toRingHom encode Core Copies Rep U r₁ y bound B₁ b₁ (tol+tol)),
    let a := Fintype.card Copies
    let b := Fintype.card Rep
    let f := Fintype.card Core
    let ρ := ⌊(a:ℝ)*b*f*((U:ℝ)^500)⁻¹⌋₊
    0 < a ∧ 0 < b ∧ 0 < f ∧
      logb 2 ((a:ℝ)*b*f) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + 1/(U:ℝ)^201 ∧
      7 + 600 * logb 2 U ≤ ((m*ℓ:ℕ):ℝ) - logb 2 a - 2 * logb 2 f ∧
      (ρ:ℝ) / ((a:ℝ)*b*f) ≤ ((U:ℝ)^500)⁻¹ → False := by
  obtain ⟨exponent,he,run⟩ := sliceGridObstruction h hk ha p e C E A η hE hη plane
  refine ⟨exponent,he,fun Ecore => ?_⟩
  filter_upwards [run 11,uniformFromLetter h k α E exponent Ecore ha hE] with j elim model
  intro U u t scale radius Q Qcore tol L F V _ _ _ _ size d m n N ℓ hfield hL hdim0 hwidth
    fw places hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    X _ _ Ξ Core Copies Rep _ _ _ _ _ _ r r₁ bits U₀ M₀ T m₂ y encode realLetters letters digitsOf
    u₀ weights c out input hu hmem hrep hh hrank hcost ops original origDen hne0 clear0 n₀ height0 hH₀
    hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx reps hsep hweight grid gridBound hgrid hinj hsize x H W C₀ B δ
    hH₁ hW hC hB hd hd₁ ho hi hw hc hm heval localBound loss hlocal hloss hbudget mass hmass single R den
    hR hden dw dc do₀ di de opBound arch hprice bound B₁ b₁ big hb hB₁ hbig hbig' hU hwQ hdim hrQ
    hbigQ hcQ hmQ hlen hUQ hsteps hcore hB₁Q hby fiber a b f ρ shape
  let op := fun v a z => ((digitsOf a z).map (letters v)).prod
  let shift := fun v a => (∑ b ∈ waveIndices y, (MvPolynomial.C (weights a b) : MvPolynomial V F) •
    op v a (u₀ a b)) + (c a).map MvPolynomial.C
  have length (a b) (hb : b ∈ waveIndices y) : (digitsOf a (u₀ a b)).length ≤ L := by
    obtain ⟨f,hf⟩ := hrep a _ (hu a b hb)
    rw [hf,List.length_map]
    exact (digitLetters_length m₂ f).le
  have arithmetic (v : ↥places) (i : V → Fin size) :=
    gridArithmetic (L := L) (d := d) (M := mass) (gridBound := gridBound)
      y u₀ weights c (letters v.val) digitsOf out input R (den v) hR (hden v) dw dc do₀ di
      (by
        intro a b _ q hq
        obtain ⟨l,hl,rfl⟩ := hmem a _ q hq
        exact de v a l hl)
      (fun τ a b => hh.1 a b τ.toRingHom) (fun τ a => hh.2.1 a τ.toRingHom)
      (fun τ => hh.2.2.1 τ.toRingHom) (fun τ => hh.2.2.2 τ.toRingHom) length
      (by
        intro τ a b _ q hq r s
        obtain ⟨l,hl,rfl⟩ := hmem a _ q hq
        have hp := single v.val v.property a l hl r s
        exact ⟨hp.1,hp.2 τ⟩)
      (by positivity) (by positivity) (by positivity) hmass
      (fun z => grid v.val z (i z)) (fun z => hgrid v.val v.property z _)
  have recAt (v : ↥places) :=
    waveReceive (d := d) (embed v) (x v) y u₀ weights c realLetters (letters v.val) digitsOf
      (hw v) (hc v) length
      (by
        intro a b _ q hq i j
        obtain ⟨l,hl,rfl⟩ := hmem a _ q hq
        exact (single v.val v.property a l hl i j).1)
      (by
        intro a b _ q hq
        obtain ⟨l,hl,rfl⟩ := hmem a _ q hq
        exact hm v a l hl)
      (by
        intro a b _ q hq
        obtain ⟨l,hl,rfl⟩ := hmem a _ q hq
        exact heval v a l hl)
      (hW v) (hC v) (hB v) (hd v) (hd₁ v)
  refine elim F V size (L*d) m n N ℓ hfield hL hdim0 hwidth fw places hs K embed hdense
    prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀ X ops out input origDen hne0
    clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx reps hsep hweight shift grid hinj
    hsize (fun v hv => (recAt ⟨v,hv⟩).1) x H localBound loss hH₁ hlocal
    (fun v => mul_nonneg (hW v) (mul_nonneg (hd v) (pow_nonneg (zero_le_one.trans (hB v)) L)))
    hloss ho hi (fun v => (recAt v).2.1) (fun v => (recAt v).2.2) hbudget
    (scale * radius^E) (fun v _ => R * ((R^2 * (den v)^L)^(m*ℓ) * R))
    (fun v i => (arithmetic v i).1) ?_ ?_
    (fun v i => (arithmetic v i).2.1.trans (hprice v)) le_rfl ?_
  · intro v i r s
    exact (arithmetic v i).2.2.1 _ _
  · intro v i τ r s
    exact ((arithmetic v i).2.2.2 τ _ _).trans (hprice v)
  · intro v hv i σ hσ
    refine ⟨f,b,a,ρ,shape,?_⟩
    have htol : 0 ≤ tol + tol := by unfold tol; positivity
    have hop : opBound ≤ Q :=
      ((le_add_of_nonneg_right htol).trans
        ((le_add_of_nonneg_right htol).trans hbig')).trans hbigQ
    have res := model places letters d mass encode single r₁ y bound B₁ b₁ big
      out input weights c digitsOf u₀ grid gridBound hgrid v hv i σ (fiber v hv i σ hσ)
      hbig hbig' hk hu hmem hrep hh hrank hcost 1 hb hB₁ zero_le_one hmass
      hU hwQ hdim hrQ hop hbigQ (hbig.trans hbigQ) hcQ hmQ hlen hUQ hsteps
      hcore hB₁Q hby 1 one_ne_zero (by intro τ; simp)
    simpa only [map_one,one_smul] using res

#print axioms orbitGridObstruction
end Q484.ExtensionsFull

