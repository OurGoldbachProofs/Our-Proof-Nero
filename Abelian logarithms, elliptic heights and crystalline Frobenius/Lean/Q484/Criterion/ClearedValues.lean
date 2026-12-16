import Q484.Tensor.ValueLifts
import Q484.Tensor.WordClear
import Q484.Tensor.WordScale
import Q484.Criterion.ClearAndSelect
import Q484.Tensor.PathValues

namespace Q484.Criterion
open Q484.Tensor Q484.Readout Q484.Smooth
open scoped NumberField
open NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 1200000 in
theorem assemble_cleared_values {P : Type*} [Field P] (fp : P) {F I J V : Type} [Field F] [NumberField F]
    [Fintype J] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t d n : ℕ)
    (words : List (Matrix I I F)) (endpoint : Matrix I J F)
    (poly : Ideal (RingOfIntegers F) → List (Matrix I I (MvPolynomial V F)))
    (term : Ideal (RingOfIntegers F) → Matrix I J (MvPolynomial V F))
    (grid : Ideal (RingOfIntegers F) → V → Fin (t * ((n + 1) * d) + 1) → F) :
    let L := fun v : ↥s => (poly v.val).map (fun M => M.map (MvPolynomial.map (σ v)))
    let D := fun v : ↥s => (term v.val).map (MvPolynomial.map (σ v))
    let W := fun v : ↥s => words.map (fun M => M.map (σ v))
    let E := fun v : ↥s => endpoint.map (σ v)
    let nodes := fun (v : ↥s) u r => σ v (grid v.val u r)
    let A := fun ij : (Fin t → I) × (Fin t → J) => pathTensor (words.prod * endpoint) ij.1 ij.2
    let T := fun v (a : V → Fin (t * ((n + 1) * d) + 1)) (ij : (Fin t → I) × (Fin t → J)) =>
      pathTensor (((poly v).prod * term v).map (eval (fun u => grid v u (a u)))) ij.1 ij.2
    ∀
    (hn : ∀ v, (L v).length = n)
    (hL : ∀ v, ∀ P ∈ L v, ∀ i j, (P i j).totalDegree ≤ d)
    (hD : ∀ v i j, (D v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v)
    (hnodes : ∀ v a, Function.Injective (nodes v a))

    (B δ : ↥s → ℝ) (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v)
    (hw : ∀ v, List.Forall₂ (fun (Y : Matrix I I (K v))
      (P : Matrix I I (MvPolynomial V (K v))) =>
      ∀ i j, localPair (B v) (δ v) (Y i j) (eval (x v) (P i j))) (W v) (L v))
    (he : ∀ v i j, localPair (B v) (δ v) (E v i j) (eval (x v) (D v i j)))
    (cover : CenteredDiscCover F) (q : ℕ) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal) (hne : ∀ v ∈ s, v ≠ ⊥)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖σ v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ u : 𝓞 F, u ∉ v.val → ‖σ v (algebraMap (𝓞 F) F u)‖ = 1)
    (b : ↥s → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ e v.val) (prec : ℝ)
    (hP : ∀ v, 1 ≤ ‖σ v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ prec)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (gain : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * (discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3) ≤
      (∑ v ∈ s, (e v : ℝ) * Real.logb 2 (Ideal.absNorm v : ℝ)) /
        (Module.finrank ℚ F : ℝ))
    (hden : ∀ i j, IdealClears G ((words.prod * endpoint) i j))
    (Y : (Fin t → I) × (Fin t → J) → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hbar : conjEmbedding σ₀ ≠ σ₀)
    (err M : ℝ) (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ err)
    (size : ∀ τ, ‖embeddedArray A τ‖ ≤ M)
    (hprop : ∀ v, δ v * B v ^ n * (B v ^ (n+1)) ^ t ≤ (2 : ℝ)^(-prec))
    (valid : 𝓞 F → Ideal (𝓞 F) → (V → Fin (t * ((n + 1) * d) + 1)) → F → Prop)
    (select : ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) → ∀ v ∈ s, ∀ i, ∀ x : F, ∃ z,
      z - x ∈ sampleShift q R ((algebraMap (𝓞 F) F a)^t • T v i) ∧ valid a v i z),
    ∃ a ∈ G, a ≠ 0 ∧ (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) ∧ ∃ ξ : F, ∃ data : LocalData fp F ((Fin t → I) × (Fin t → J)) q R,
      ‖traceVector Y - rawVector ξ ((algebraMap (𝓞 F) F a)^t • A)‖ ≤
        err + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ∧
      ∃ lift : Ideal (𝓞 F) → (V → Fin (t * ((n + 1) * d) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ ((algebraMap (𝓞 F) F a)^t • A)
          lift (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) ∧
        ∀ v ∈ s, ∀ i, valid a v i (lift v i) := by
  intro L D W E nodes A T hn hL hD x hnodes B δ hB hd hw he cover q e hs hne loc hint
    hunit b hb prec hP G hG gain hden Y σ₀ hbar err M realErr size hprop valid select
  obtain ⟨a, ha, ha0, hmax, η, hη, hout, hreal⟩ := clearAndSelect cover q s e hs hne R loc K σ
    hint hunit b hb prec hP t G hG gain A Y σ₀ hbar realErr size
  let z := algebraMap (𝓞 F) F a
  let U := fun v i => z ^ t • T v i
  have hgrid (v : ↥s) := grid_bound (fun i j => σ v (U v.val i j))
  choose bound hpos hsize using hgrid
  have hA : ∀ m : Ideal (𝓞 F), m.IsMaximal → m ∉ s → ∀ ij, (z ^ t • A) ij ∈ R m := by
    intro m hm _ ij
    change z ^ t * pathTensor (words.prod * endpoint) ij.1 ij.2 ∈ R m
    rw [← wordClearScale, Matrix.mul_smul]
    simp only [pathTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    apply Subring.prod_mem
    intro k _
    obtain ⟨y,hy⟩ := hden (ij.1 k) (ij.2 k) a ha
    unfold z
    rw [hy]
    have h1 : (1 : 𝓞 F) ∉ m := by
      intro hone
      apply hm.ne_top
      apply top_unique
      intro w _
      simpa using m.mul_mem_left w hone
    simpa using loc m hm y 1 h1
  have assembly : ∃ data : LocalData fp F ((Fin t → I) × (Fin t → J)) q R,
      data.A = z ^ t • A ∧ data.ξ = 2 ^ q * η ∧ data.s = s ∧
      ∃ lift : Ideal (𝓞 F) → (V → Fin (t * ((n + 1) * d) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) (2 ^ q * η) (z ^ t • A) lift U ∧
        ∀ v ∈ s, ∀ i, valid a v i (lift v i) := by
    refine assemble_path_lifts fp s R K σ hσ ultra hr t d n L
      (fun v => (C (σ v z) : MvPolynomial V (K v)) • D v) hn hL ?_ x nodes hnodes W
      (fun v => σ v z • E v) B δ hB hd hw ?_ (z ^ t • A) U ?_ ?_ q (2 ^ q * η)
      bound hpos hsize (fun v => scaled_residual (σ v) q η prec _ (hη v) (hprop v))
      hs loc (valid a) (select a ha ha0 hmax) hout hA
    · intro v i j
      rw [Matrix.smul_apply, smul_eq_mul]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hD v i j)
    · intro v i j
      have hz := hint v a
      have h := he v i j
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, eval_C, localPair, ← mul_sub,
        norm_mul]
      exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hz).trans h.1,
        (mul_le_of_le_one_left (norm_nonneg _) hz).trans h.2.1,
        (mul_le_of_le_one_left (norm_nonneg _) hz).trans h.2.2⟩
    · intro v ij
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, wordClearScale]
      exact congrArg ((σ v z)^t * ·) (pathValuesA (σ v) words endpoint ij)
    · intro v i ij
      simp only [U, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, wordClearSample]
      exact congrArg ((σ v z)^t * ·) (pathValuesT (σ v) (poly v.val) (term v.val) (grid v.val) i ij)
  obtain ⟨data, _, _, _, lift, hx, hv⟩ := assembly
  exact ⟨a, ha, ha0, hmax, _, data, hreal, lift, hx, hv⟩

end Q484.Criterion

