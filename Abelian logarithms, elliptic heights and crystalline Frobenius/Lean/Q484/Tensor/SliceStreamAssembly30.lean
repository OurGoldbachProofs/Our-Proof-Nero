import Q484.Tensor.SliceAssembly30
import Q484.Tensor.SliceStream

namespace Q484.Tensor
open IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 1800000 in
theorem assemble_slice_stream30 {P : Type*} [Field P] (fp : P) {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hplace : place ≠ ⊥)
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)] [∀ v, IsUltrametricDist (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)


    (t d : ℕ) (ops : Fin (m₀*s₀) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m₀ N s₀) I F) (input : Matrix I (sliceEndpoint H m₀ N s₀) F)
    (poly : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → Matrix I I (MvPolynomial V F))
    (grid : Ideal (𝓞 F) → V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1) → F) :
    let endpoint := sliceMatrix ops word out input
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let nodes := fun (v : ↥s) (u : V) (r : Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) => σ v (grid v.val u r)
    let A := fun ij : SlicePaths H m₀ N s₀ t => pathTensor endpoint ij.1 ij.2
    let target := identityPower (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t ∘ sliceEntries H m₀ N s₀ t
    let T := fun (v : Ideal (RingOfIntegers F)) (a : V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) (ij : SlicePaths H m₀ N s₀ t) =>
      pathTensor ((term v).map (eval (fun u => grid v u (a u)))) ij.1 ij.2
    ∀
    (x : ∀ v, V → K v) (hnodes : ∀ v a, Function.Injective (nodes v a))
    (m prec : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)


    (hop : ∀ v z i j, localPair ((2 : ℝ)^m) ((2 : ℝ)^(-(20 * prec)))
      (σ v (ops z i j)) (eval (x v) (MvPolynomial.map (σ v) (poly v.val z i j))))
    (ho : ∀ v i j, ‖σ v (out i j)‖ ≤ (2 : ℝ)^m)
    (hi : ∀ v i j, ‖σ v (input i j)‖ ≤ (2 : ℝ)^m)
    (hdeg : ∀ v z i j, (MvPolynomial.map (σ v) (poly v.val z i j)).totalDegree ≤ d)
    (cover : DiscCover F) (q : ℕ) (ht : s = primesOverFinset place (𝓞 F))
    (hs : ∀ v ∈ s, v.IsMaximal) (hne : ∀ v ∈ s, v ≠ ⊥)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)

    (hunit : ∀ v, ∀ u : 𝓞 F, u ∉ v.val → ‖σ v (algebraMap (𝓞 F) F u)‖ = 1)
    (hnorm : ∀ v, ‖σ v (p : F)‖ = (p : ℝ)⁻¹)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (gain : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * (discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3) ≤
      (((Ideal.span {(p : ℤ)}).ramificationIdx' place * (Ideal.span {(p : ℤ)}).inertiaDeg' place : ℕ) : ℝ) /
        (Module.finrank ℚ Base : ℝ) * (prec - Real.logb 2 p))

    (hden : ∀ a, IdealClears G (sliceK ops word out input a))
    (σ₀ : F →ₐ[ℚ] ℂ) (hbar : conjEmbedding σ₀ ≠ σ₀)
    (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hb : ∀ (σ : F →+* ℂ) a, ‖σ (sliceK ops word out input a)‖ ≤ B)
    (he : Real.sqrt (∑ a, ‖σ₀ (sliceK ops word out input a) - exactTest N s₀ m₀ H a‖^2) ≤ ε)
    (budget : m * (((m₀*s₀ : ℕ) : ℝ) + 2) * ((0 : ℝ) + (0 + 1 : ℝ) * t + 1) ≤ 10 * prec)
    (valid : 𝓞 F → Ideal (𝓞 F) → (V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) → F → Prop)
    (select : ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) → ∀ v ∈ s, ∀ i, ∀ x : F, ∃ z,
      z - x ∈ sampleShift q R ((algebraMap (𝓞 F) F a)^t • T v i) ∧ valid a v i z),
    ∃ a ∈ G, a ≠ 0 ∧ (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) ∧ ∃ ξ : F, ∃ data : LocalData fp F (SlicePaths H m₀ N s₀ t) q R,
      ‖traceVector target - rawVector ξ ((algebraMap (𝓞 F) F a)^t • A)‖ ≤
        Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * (t * ε * (1 + ε) ^ t) + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * (Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * B ^ t) ∧
      ∃ lift : Ideal (𝓞 F) → (V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ ((algebraMap (𝓞 F) F a)^t • A)
          lift (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) ∧
        ∀ v ∈ s, ∀ i, valid a v i (lift v i) := by


  intro endpoint term nodes A target T x hnodes m prec hm hprec hop ho hi hdeg
    cover q ht hs hne loc hunit hnorm G hG gain hden σ₀ hbar B ε hB hε hb he
    budget valid select
  obtain ⟨realErr,size⟩ := slice_stream_bounds t ops out input σ₀ hB hε
    (fun τ i j => by rw [sliceMatrix_sliceK]; exact hb τ _) he
  exact assemble_slice30 fp p place hplace s R K σ hσ ultra hr t (m₀*s₀) d ops word out input poly
    grid x hnodes m prec hm hprec (fun w => (word_length w).le) hop ho hi hdeg
    cover q ht hs hne loc hunit hnorm G hG gain
    (fun i j => by rw [sliceMatrix_sliceK]; exact hden _) target σ₀ hbar _ _ realErr size
    budget valid select

end Q484.Tensor


