import Q484.Tensor.WavePrecision
import Q484.Tensor.TowerStations
import Q484.Tensor.SlicePair

namespace Q484.Tensor
open IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 1800000 in
theorem assemble_slice30 {P : Type*} [Field P] (fp : P) {F I J V Z W : Type} [Field F] [NumberField F]
    [Fintype W] [DecidableEq W] [DecidableEq J] [Fintype J] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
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

    (t n d : ℕ) (ops : Z → Matrix I I F) (words : W → List Z)
    (out : Matrix J I F) (input : Matrix I J F)
    (poly : Ideal (𝓞 F) → Z → Matrix I I (MvPolynomial V F))
    (grid : Ideal (𝓞 F) → V → Fin (t * ((0 + 1) * ((n + 2)*d)) + 1) → F) :
    let endpoint := sliceMatrix ops words out input
    let term := fun v => sliceMatrix (poly v) words (out.map C) (input.map C)
    let nodes := fun (v : ↥s) (u : V) (r : Fin (t * ((0 + 1) * ((n + 2)*d)) + 1)) => σ v (grid v.val u r)
    let A := fun ij : (Fin t → W × J) × (Fin t → J) => pathTensor (endpoint) ij.1 ij.2
    let T := fun (v : Ideal (RingOfIntegers F)) (a : V → Fin (t * ((0 + 1) * ((n + 2)*d)) + 1)) (ij : (Fin t → W × J) × (Fin t → J)) =>
      pathTensor ((term v).map (eval (fun u => grid v u (a u)))) ij.1 ij.2
    ∀
    (x : ∀ v, V → K v) (hnodes : ∀ v a, Function.Injective (nodes v a))
    (m prec : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)

    (hlen : ∀ w, (words w).length ≤ n)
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
    (hden : ∀ i j, IdealClears G (endpoint i j))
    (target : (Fin t → W × J) × (Fin t → J) → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hbar : conjEmbedding σ₀ ≠ σ₀)
    (err Umax : ℝ) (realErr : ‖traceVector target - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ err)
    (size : ∀ τ, ‖embeddedArray A τ‖ ≤ Umax)

    (budget : m * ((n : ℝ) + 2) * ((0 : ℝ) + (0 + 1 : ℝ) * t + 1) ≤ 10 * prec)
    (valid : 𝓞 F → Ideal (𝓞 F) → (V → Fin (t * ((0 + 1) * ((n + 2)*d)) + 1)) → F → Prop)
    (select : ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) → ∀ v ∈ s, ∀ i, ∀ x : F, ∃ z,
      z - x ∈ sampleShift q R ((algebraMap (𝓞 F) F a)^t • T v i) ∧ valid a v i z),
    ∃ a ∈ G, a ≠ 0 ∧ (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) ∧ ∃ ξ : F, ∃ data : LocalData fp F ((Fin t → W × J) × (Fin t → J)) q R,
      ‖traceVector target - rawVector ξ ((algebraMap (𝓞 F) F a)^t • A)‖ ≤
        err + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * Umax ∧
      ∃ lift : Ideal (𝓞 F) → (V → Fin (t * ((0 + 1) * ((n + 2)*d)) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ ((algebraMap (𝓞 F) F a)^t • A)
          lift (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) ∧
        ∀ v ∈ s, ∀ i, valid a v i (lift v i) := by

  intro endpoint term nodes A T x hnodes m prec hm hprec hlen hop ho hi hdeg
    cover q ht hs hne loc hunit hnorm G hG gain hden target σ₀ hbar err Umax realErr
    size budget valid select
  obtain ⟨e, β, hβ, hP, hg⟩ := towerGain p place hplace s hs ht prec _ hprec gain K σ hnorm
  have h := assemble_cleared_values fp s R K σ hσ ultra hr t ((n+2)*d) 0 [] endpoint
    (fun _ => []) term grid
  simp only [List.prod_nil, Matrix.one_mul] at h
  have hmap (v : ↥s) :
      (term v.val).map (MvPolynomial.map (σ v)) =
        sliceMatrix (fun z => (poly v.val z).map (MvPolynomial.map (σ v))) words
          ((out.map (σ v)).map C) ((input.map (σ v)).map C) := by
    unfold term
    rw [sliceMatrix_map]
    congr 1 <;> ext i j : 1 <;> simp
  have hb : 1 ≤ (2 : ℝ)^m := Real.one_le_rpow (by norm_num) hm
  refine h (fun _ => rfl) (fun _ _ hm' => by simp at hm') ?_ x hnodes
    (fun _ => ((2 : ℝ)^m)^(n+2)) (fun _ => (2 : ℝ)^(-(20 * prec)) * ((2 : ℝ)^m)^(n+1))
    (fun _ => one_le_pow₀ hb) (fun _ => by positivity) (fun _ => .nil) ?_
    ((centered_iff_disc F).mpr cover) q e hs hne loc (fun v => rounded_integral (σ v))
    hunit β hβ prec hP G hG hg hden target σ₀ hbar err Umax realErr size ?_ valid select
  · intro v i j
    rw [hmap]
    exact sliceMatrix_degree_const _ words _ _ hlen (hdeg v) i j
  · intro v i j
    unfold endpoint
    rw [hmap, sliceMatrix_map]
    exact slicePair (ultra v) _ _ words _ _ (x v) hb (by positivity) hlen (hop v)
      (ho v) (hi v) i j
  · intro v
    have hh := propagated_residual20 m prec n 0 t hm hprec (by simpa using budget)
    dsimp only at hh
    simp only [pow_zero, mul_one, pow_one] at hh ⊢
    convert hh using 1
    ring

end Q484.Tensor


