import Q484.Criterion.ClearedValues
import Q484.Tensor.WordScale
import Q484.Tensor.WordDegree
import Q484.Tensor.ValueLifts

namespace Q484.Tensor
open Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 1800000 in
theorem assemble_cleared_words {P : Type*} [Field P] (fp : P) {F I J V Z U W : Type} [Field F] [NumberField F]
    [Fintype J] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t b r : ℕ) (zs : List Z) (a : Z → Finset W) (w : Z → W → F) (c : Z → Matrix I I F)
    (letters : Z → W → List U) (last : Z → W → U)
    (op : U → Matrix I I F) (sample : Ideal (RingOfIntegers F) → U → Matrix I I (MvPolynomial V F))
    (ae : Finset W) (we : W → F) (ce : Matrix I J F) (letr : W → List U)
    (E : W → Matrix I J F) (D : Ideal (RingOfIntegers F) → W → Matrix I J (MvPolynomial V F))
    (grid : Ideal (RingOfIntegers F) → V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1) → F) :


    let words := zs.map fun z => weightedWords (a z) (w z) (c z) (letters z) op
      (fun k => op (last z k))
    let endpoint := weightedWords ae we ce letr op E
    let poly := fun v : Ideal (RingOfIntegers F) => zs.map fun z => weightedWords (a z) (fun k => C (w z k))
      ((c z).map C) (letters z) (sample v) (fun k => sample v (last z k))
    let term := fun v : Ideal (RingOfIntegers F) => weightedWords ae (fun k => C (we k)) (ce.map C) letr (sample v) (D v)
    let nodes := fun (v : ↥s) (u : V) (r : Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) => σ v (grid v.val u r)
    let A := fun ij : (Fin t → I) × (Fin t → J) => pathTensor (words.prod * endpoint) ij.1 ij.2
    let T := fun (v : Ideal (RingOfIntegers F)) (a : V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) (ij : (Fin t → I) × (Fin t → J)) =>
      pathTensor (((poly v).prod * term v).map (eval (fun u => grid v u (a u)))) ij.1 ij.2
    ∀
    (x : ∀ v, V → K v) (hnodes : ∀ v a, Function.Injective (nodes v a))
    (M ε : ↥s → ℝ) (hM : ∀ v, 1 ≤ M v) (hε : ∀ v, 0 < ε v)
    (hl : ∀ z k, k ∈ a z → (letters z k).length ≤ r)
    (hle : ∀ k ∈ ae, (letr k).length ≤ r)
    (hw : ∀ v z k, k ∈ a z → ‖σ v (w z k)‖ ≤ M v)
    (hc : ∀ v z i j, ‖σ v (c z i j)‖ ≤ M v * M v ^ (r+1))
    (hwe : ∀ v k, k ∈ ae → ‖σ v (we k)‖ ≤ M v)
    (hce : ∀ v i j, ‖σ v (ce i j)‖ ≤ M v * M v ^ (r+1))
    (ha : ∀ v u i j, localPair (M v) (ε v) (σ v (op u i j))
      (eval (x v) (MvPolynomial.map (σ v) (sample v.val u i j))))
    (he : ∀ v k, k ∈ ae → ∀ i j, localPair (M v) (ε v) (σ v (E k i j))
      (eval (x v) (MvPolynomial.map (σ v) (D v.val k i j))))
    (hdeg : ∀ v u i j, (MvPolynomial.map (σ v) (sample v.val u i j)).totalDegree ≤ b)
    (hde : ∀ v k, k ∈ ae → ∀ i j, (MvPolynomial.map (σ v) (D v.val k i j)).totalDegree ≤ b)


    (cover : CenteredDiscCover F) (q : ℕ) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal) (hne : ∀ v ∈ s, v ≠ ⊥)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖σ v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ u : 𝓞 F, u ∉ v.val → ‖σ v (algebraMap (𝓞 F) F u)‖ = 1)
    (β : ↥s → 𝓞 F) (hβ : ∀ v, β v ∈ v.val ^ e v.val) (prec : ℝ)
    (hP : ∀ v, 1 ≤ ‖σ v (algebraMap (𝓞 F) F (β v))‖ * (2 : ℝ) ^ prec)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (gain : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * (discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3) ≤
      (∑ v ∈ s, (e v : ℝ) * Real.logb 2 (Ideal.absNorm v : ℝ)) /
        (Module.finrank ℚ F : ℝ))
    (hden : ∀ i j, IdealClears G ((words.prod * endpoint) i j))
    (Y : (Fin t → I) × (Fin t → J) → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hbar : conjEmbedding σ₀ ≠ σ₀)
    (err Umax : ℝ) (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ err)
    (size : ∀ τ, ‖embeddedArray A τ‖ ≤ Umax)
    (hprop : ∀ v, M v * (ε v * M v ^ r) * (M v * M v ^ (r+1)) ^ zs.length *
      ((M v * M v ^ (r+1)) ^ (zs.length+1)) ^ t ≤ (2 : ℝ)^(-prec))
    (valid : 𝓞 F → Ideal (𝓞 F) → (V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) → F → Prop)
    (select : ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) → ∀ v ∈ s, ∀ i, ∀ x : F, ∃ z,
      z - x ∈ sampleShift q R ((algebraMap (𝓞 F) F a)^t • T v i) ∧ valid a v i z),
    ∃ a ∈ G, a ≠ 0 ∧ (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) ∧ ∃ ξ : F, ∃ data : LocalData fp F ((Fin t → I) × (Fin t → J)) q R,
      ‖traceVector Y - rawVector ξ ((algebraMap (𝓞 F) F a)^t • A)‖ ≤
        err + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * Umax ∧
      ∃ lift : Ideal (𝓞 F) → (V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ ((algebraMap (𝓞 F) F a)^t • A)
          lift (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) ∧
        ∀ v ∈ s, ∀ i, valid a v i (lift v i) := by
  intro words endpoint poly term nodes A T x hnodes M ε hM hε hl hle hw hc hwe hce
    ha he hdeg hde cover q e hs hne loc hint hunit β hβ prec hP G hG gain hden Y σ₀ hbar err
    Umax realErr size hprop valid select

  let B := fun v : ↥s => M v * M v ^ (r+1)
  let δ := fun v : ↥s => M v * (ε v * M v ^ r)
  have hb : ∀ v, 1 ≤ B v := fun v => one_le_mul_of_one_le_of_one_le (hM v) (one_le_pow₀ (hM v))
  have hd : ∀ v, 0 < δ v := fun v => mul_pos (zero_lt_one.trans_le (hM v))
    (mul_pos (hε v) (pow_pos (zero_lt_one.trans_le (hM v)) _))
  refine assemble_cleared_values fp s R K σ hσ ultra hr t ((r+1)*b) zs.length words endpoint poly term grid
    ?_ ?_ ?_ x hnodes B δ hb hd
    (fun v => weightedWords_chain (σ v) (ultra v) zs a w c letters last op (sample v.val)
      (x v) (hM v) (hε v).le (hw v) (hc v) hl (ha v))
    (fun v => weightedWords_pair (σ v) (ultra v) ae we ce letr op E (sample v.val) (D v.val)
      (x v) (hM v) (hε v).le (hwe v) (hce v) hle (ha v) (he v))
    cover q e hs hne loc hint hunit β hβ prec hP G hG gain hden Y σ₀ hbar err Umax realErr
    size hprop valid select
  · intro v
    simp [poly]
  · intro v P hP i j
    obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hP
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact weightedWords_map_degree (σ v) (a z) (w z) (c z) (letters z)
      (sample v.val) (fun k => sample v.val (last z k)) r b (hl z) (hdeg v)
      (fun k _ => hdeg v (last z k)) i j
  · intro v i j
    exact weightedWords_map_degree (σ v) ae we ce letr (sample v.val) (D v.val)
      r b hle (hdeg v) (hde v) i j

end Q484.Tensor

