import Q484.Tensor.JointAssembly
import Q484.Tensor.GridSelect
import Q484.Tensor.JointBits

namespace Q484.Tensor
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 5000000 in
theorem assemble_selected_joint {P : Type*} [Field P] (fp : P) {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hplace : place ≠ ⊥)
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)] [∀ v, IsUltrametricDist (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)

    [NeZero N] {Y Y₀ : Fin m₀ → Type}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (Y₀ j)] [∀ j, DecidableEq (Y₀ j)]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (hbar : conjEmbedding σ₀ ≠ σ₀) (ii : F) (hii : σ₀ ii = Complex.I) (bits : ℕ)
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ Y₀ j)
    (A₀ : ∀ j, Matrix (Y j) (Y₀ j) ℂ) (D : ∀ j, Matrix (Y₀ j) (Y j) ℂ)
    {b : Fin m₀ → ℝ}
    (hda : ∀ j, D j * A₀ j = 1) (had : ∀ j, A₀ j * D j = 1)
    (ha : ∀ j i k, ‖A₀ j i k‖ ≤ b j) (hd' : ∀ j i k, ‖D j i k‖ ≤ b j)
    (y : ℝ) (E : Fin (m₀*s₀) × Bool → ℤ → Matrix I I ℂ)
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    {δ B₀ ρ : ℝ} {U M P₀ r T₀ : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ((distinguishedLift e (piMatrix (waveTerm f A₀ D t u)) - E t u).rank : ℝ) ≤ ρ)
    (he₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ₀ (Z t u i j)‖ ≤ δ)
    (hM : (∏ j, ((N : ℝ) * b j)) ≤ 2^M)
    (hsmall : ((waveIndices y).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B₀) ≤ 1 / 2^(P₀+1))
    (hsize : ((waveIndices y).card : ℝ) * (δ + B₀) ≤ 2^T₀)
    (hrank : ∀ t : Fin (m₀*s₀) × Bool,
      H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) *
          ∏ k ∈ Finset.univ.erase (gridActive t), (Fintype.card (Y k) : ℝ)) +
          (waveIndices y).card * ρ ≤ r)
    (hrd : r ≤ 2^U) (hbits₀ : P₀+U+(2*U+2*M+T₀+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m₀*s₀+1 ≤ U)
    (hu₀ : 1024 ≤ U) (hm₀ : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P₀)
    (hx : 0 ≤ y) (hx' : (U:ℝ)^1203 ≤ y^3)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (hden₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, IdealClears J (Z t u i j))
    (hB : 0 ≤ B₀) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ (τ : F →+* ℂ) i j, ‖τ (Z t u i j)‖ ≤ B₀)
    (t d : ℕ)
    (shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    (grid : Ideal (𝓞 F) → V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1) → F) :

    ∃ u : Fin (m₀*s₀) × Bool → ℕ → ℤ,
    ∃ w : Fin (m₀*s₀) × Bool → ℕ → F,
    ∃ c : Fin (m₀*s₀) × Bool → Matrix I I F,
    ∃ out : Matrix (sliceEndpoint H m₀ N s₀) I F, ∃ input : Matrix I (sliceEndpoint H m₀ N s₀) F,
    ∃ G : Ideal (𝓞 F), G ≠ ⊥ ∧
      normalizedLogNorm G = 2 * (bits * Real.log 2) +
          ((m₀*s₀ : ℕ) : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J) ∧
      (∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r) ∧
      (∀ t k, k ∈ waveIndices y → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) ∧
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k)) ∧
      (∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (c t i j)) ∧
      (∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j)) ∧
      (∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j)) ∧
    let B := max 1 ((Fintype.card I : ℝ)^(m₀*s₀+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
          (((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B₀) +
            (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T₀+1) + 2 / (2 : ℝ)^bits))^(m₀*s₀))
    let ε := 1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s₀ m₀ H a‖^2)
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • Z t (u t k)) + c
    let op : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F) :=
      fun v t z => shift v t z * (corr v t z).map C + (lift v t z).map C
    let poly := fun v t =>
      (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op v t (u t k)) + (c t).map C
    let endpoint := sliceMatrix ops word out input
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let nodes := fun (v : ↥s) (u : V) (r : Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) => σ v (grid v.val u r)
    let A := fun ij : SlicePaths H m₀ N s₀ t => pathTensor endpoint ij.1 ij.2
    let target := identityPower (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t ∘ sliceEntries H m₀ N s₀ t
    let Node := V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)
    let T := fun (v : Ideal (RingOfIntegers F)) (a : V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) (ij : SlicePaths H m₀ N s₀ t) =>
      pathTensor ((term v).map (eval (fun u => grid v u (a u)))) ij.1 ij.2
    ∀
    (x : ∀ v, V → K v) (hnodes : ∀ v a, Function.Injective (nodes v a))
    (m prec : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)

    (hm_bits : (bits : ℝ) ≤ m)

    (hshift : ∀ v t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ i j,
      localPair ((2 : ℝ)^m) ((2 : ℝ)^(-40*prec)) (σ v (Z t z i j))
        (eval (x v) (((shift v.val t z).map (MvPolynomial.map (σ v)) *
          ((corr v.val t z).map (σ v)).map C + ((lift v.val t z).map (σ v)).map C :
          Matrix I I (MvPolynomial V (K v))) i j)))
    (hdeg : ∀ v t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ i j,
      (MvPolynomial.map (σ v) (shift v.val t z i j)).totalDegree ≤ d)
    (cover : DiscCover F) (q : ℕ) (ht : s = primesOverFinset place (𝓞 F))
    (hs : ∀ v ∈ s, v.IsMaximal) (hne : ∀ v ∈ s, v ≠ ⊥)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)

    (hunit : ∀ v, ∀ u : 𝓞 F, u ∉ v.val → ‖σ v (algebraMap (𝓞 F) F u)‖ = 1)
    (hnorm : ∀ v, ‖σ v (p : F)‖ = (p : ℝ)⁻¹)

    (gain : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * (discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3) ≤
      (((Ideal.span {(p : ℤ)}).ramificationIdx' place * (Ideal.span {(p : ℤ)}).inertiaDeg' place : ℕ) : ℝ) /
        (Module.finrank ℚ Base : ℝ) * (prec - Real.logb 2 p))

    (small : m ≤ 10 * prec)
    (budget : 2 * m * (((m₀*s₀ : ℕ) : ℝ) + 2) * ((0 : ℝ) + (0 + 1 : ℝ) * t + 1) ≤ 29 * prec)
    (imag : L) (himag : imag ^ 2 = -1) (htpos : 0 < t)
    (den : Ideal (𝓞 F) → Ideal (𝓞 F)) (hden : ∀ v ∈ s, den v ≠ ⊥)
    (hop : ∀ v ∈ s, ∀ k : Node, ∀ z i j,
      IdealClears (den v) (eval (fun u => grid v u (k u)) (poly v z i j)))
    (hsub : ∀ v ∈ s, den v ≤ Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[L] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ τ, good τ → good (conjEmbedding τ))
    (scale radius β γ η cost : ℝ) (hscale : 0 < scale) (hrad : 2 ≤ radius)
    (hbase : radius ^ (-γ) * (Module.finrank ℚ L : ℝ) < 2)
    (hcost : cost ≤ scale * radius ^ (β - 1))
    (hbudget : ∀ v ∈ s, Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (Ideal.absNorm (den v ^ (m₀*s₀+2)) : ℝ) /
        (Module.finrank ℚ F : ℝ)) ≤ cost)
    (coord : (Fin (m₀*s₀) → Bool) × sliceEndpoint H m₀ N s₀ →
      sliceEndpoint H m₀ N s₀ → Space →L[ℂ] ℂ)
    (hc₁ : ∀ i j, ‖coord i j‖ ≤ 1)
    (X Y₁ : 𝓞 F → Ideal (𝓞 F) → Node → (F →ₐ[ℚ] ℂ) → Space)
    (err : ℝ) (hd0 : 0 ≤ err) (hd1 : err ≤ 1),
    let bound := fun a : 𝓞 F => ∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤
      3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    let valid := fun (a : 𝓞 F) (v : Ideal (𝓞 F)) (k : Node) (z : F) =>
      ‖rawVector z ((algebraMap (𝓞 F) F a)^t • T v k) -
        ∑ τ ∈ Finset.univ.filter good, τ z • sampleTensorFrob coord t (Y₁ a v k τ)‖ ≤
        (2 : ℝ) ^ (-(scale * radius ^ β) + scale * radius ^ (β - 1)) +
        (2 : ℝ) ^ (-(scale * radius ^ η) + scale * radius ^ (β + γ + 2) +
          2 * scale * radius ^ (β - 1))
    (∀ a ∈ G, a ≠ 0 → bound a → ∀ v ∈ s, ∀ k : Node,
      (∀ (τ : F →ₐ[ℚ] ℂ) i j, τ ((algebraMap (𝓞 F) F a •
        (term v).map (eval (fun u => grid v u (k u)))) i j) = coord i j (X a v k τ)) ∧
      (∀ τ ∈ Finset.univ.filter good, ‖X a v k τ - Y₁ a v k τ‖ ≤ err) ∧
      (∑ τ ∈ Finset.univ.filter (fun j => ¬ good j),
        Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * ‖X a v k τ‖ ^ t) ≤
        (2 : ℝ) ^ (scale * radius ^ (β - 1)) ∧
      (∑ τ ∈ Finset.univ.filter good,
        Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) *
          (t * err * (‖X a v k τ‖ + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(scale * radius ^ η) + 2 * scale * radius ^ (β - 1))) →
    ∃ a ∈ G, a ≠ 0 ∧ (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) ∧ ∃ ξ : F, ∃ data : LocalData fp F (SlicePaths H m₀ N s₀ t) q R,
      ‖traceVector target - rawVector ξ ((algebraMap (𝓞 F) F a)^t • A)‖ ≤
        Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * (t * ε * (1 + ε) ^ t) + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * (Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * B ^ t) ∧
      ∃ lift : Ideal (𝓞 F) → (V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ ((algebraMap (𝓞 F) F a)^t • A)
          lift (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) ∧
        ∀ v ∈ s, ∀ i, valid a v i (lift v i) := by
  obtain ⟨u,w,c,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,h⟩ :=
    assemble_joint_grid fp p place hplace s R K σ hσ ultra hr σ₀ hbar ii hii bits
      e f A₀ D hda had ha hd' y E Z hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn
      hu₀ hm₀ hp hx hx' J hJ hden₀ hB hall t d shift corr lift grid
  refine ⟨u,w,c,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,?_⟩
  intro B ε ops op poly endpoint term nodes A target Node T x hnodes m prec hm hprec
    hm_bits hshift hdeg cover q ht hs hne loc hunit hnorm gain small budget
    imag himag htpos den hden hop hsub good dec hgood hconj scale radius β γ η cost
    hscale hrad hbase hcost hbudget coord hc₁ X Y₁ err hd0 hd1 bound valid models
  have incl : ∀ M : Ideal (𝓞 F), M.IsMaximal → ∀ y : 𝓞 F,
      algebraMap (𝓞 F) F y ∈ R M := by
    intro M hmax z
    have h1 : (1 : 𝓞 F) ∉ M := by
      intro hone
      apply hmax.ne_top
      apply top_unique
      intro y _
      simpa only [mul_one] using M.mul_mem_left y hone
    simpa using loc M hmax z 1 h1
  refine h x hnodes m prec hm hprec (fun v => jointBits p (σ v) (hnorm v) hm_bits)
    hshift hdeg cover q ht hs hne loc hunit hnorm gain small budget valid ?_
  exact gridSelect imag himag q t R htpos s G poly grid word out input den hden
    (m₀*s₀) (fun w => (word_length w).le) hop
    (fun v hv i j => (ho i j).restrict (hsub v hv))
    (fun v hv i j => (hi i j).restrict (hsub v hv))
    good hgood hconj scale radius β γ η cost hscale hrad hbase hcost incl cover hbudget
    coord hc₁ X Y₁ hd0 hd1 models

end Q484.Tensor
