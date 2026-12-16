import Q484.Tensor.SliceShiftPair
import Q484.Tensor.SliceStreamAssembly30
import Q484.Tensor.SliceShiftDegree

namespace Q484.Tensor
open IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 3000000 in
theorem assemble_wave_slice30 {P : Type*} [Field P] (fp : P) {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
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



    (t d bits : ℕ) (y : ℝ) (u : Fin (m₀*s₀) × Bool → ℕ → ℤ)
    (w : Fin (m₀*s₀) × Bool → ℕ → F)
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    (c : Fin (m₀*s₀) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m₀ N s₀) I F) (input : Matrix I (sliceEndpoint H m₀ N s₀) F)

    (shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    (grid : Ideal (𝓞 F) → V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1) → F) :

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
    let T := fun (v : Ideal (RingOfIntegers F)) (a : V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) (ij : SlicePaths H m₀ N s₀ t) =>
      pathTensor ((term v).map (eval (fun u => grid v u (a u)))) ij.1 ij.2
    ∀
    (x : ∀ v, V → K v) (hnodes : ∀ v a, Function.Injective (nodes v a))
    (m prec : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)



    (hbits : ∀ v, (‖σ v (2 : F)‖⁻¹)^bits ≤ (2 : ℝ)^m)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hc : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (c t i j))
    (ho : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (hu : ∀ t k, k ∈ waveIndices y → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊)
    (hshift : ∀ v t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ i j,
      localPair ((2 : ℝ)^m) ((2 : ℝ)^(-30*prec)) (σ v (Z t z i j))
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
    (small : m ≤ 10 * prec)
    (budget : 2 * m * (((m₀*s₀ : ℕ) : ℝ) + 2) * ((0 : ℝ) + (0 + 1 : ℝ) * t + 1) ≤ 10 * prec)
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



  intro ops op poly endpoint term nodes A target T x hnodes m prec hm hprec
    hbits hw hc ho hi hu hshift hdeg cover q ht hs hne loc hunit hnorm G hG gain hden
    σ₀ hbar B ε hB hε hb he small budget valid select
  have endbits (v : ↥s) : (‖σ v (2 : F)‖⁻¹)^bits ≤ (2 : ℝ)^(2*m) :=
    (hbits v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  refine assemble_slice_stream30 fp p place hplace s R K σ hσ ultra hr t d ops out input poly
    grid x hnodes (2*m) prec (by positivity) hprec ?_
    (fun v i j => rounded_scalar (σ v) (rounded_integral (σ v))
      (rounded_denominator (σ v) bits (endbits v)) (ho i j))
    (fun v i j => rounded_scalar (σ v) (rounded_integral (σ v))
      (rounded_denominator (σ v) bits (endbits v)) (hi i j))
    (fun v => sliceShiftDegree (σ v) d y u w c (shift v.val) (corr v.val) (lift v.val)
      (fun t k hk => hdeg v t _ (hu t k hk)))
    cover q ht hs hne loc hunit hnorm G hG gain hden σ₀ hbar B ε hB hε hb he budget valid select
  intro v t i j
  apply sliceShiftPair_budget30 small
  refine sliceShiftPair30 (σ v) (ultra v) bits ((2 : ℝ)^m) ((2 : ℝ)^m) prec
    (hbits v) le_rfl y u w Z c (fun a k _ => hw a k) hc (x v)
    (shift v.val) (corr v.val) (lift v.val)
    (fun a k hk => hshift v a _ (hu a k hk)) ?_ t i j
  intro a k hk
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum,
    map_mul, MvPolynomial.map_C]

end Q484.Tensor



