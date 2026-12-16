import Q484.Tensor.ClearedWords
import Q484.Tensor.Centered
import Q484.Tensor.PointBudget
import Q484.Tensor.StationLifts
import Q484.Tensor.RoundedWords
import Q484.Tensor.LetterDegree

namespace Q484.Tensor
open Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 1800000 in
theorem assemble_cleared_stations {P : Type*} [Field P] (fp : P) {F I J V Z W Fourier Proper Full Shift Y J₀ : Type} [Field F] [NumberField F]
    [Fintype J₀] [Fintype Y] [Fintype J] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)] [∀ v, IsUltrametricDist (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t b r : ℕ) (zs : List Z) (a : Z → Finset W) (w : Z → W → F) (left : Z → Matrix I J₀ F) (right : Z → Matrix J₀ I F)
    (letters : Z → W → List (StationLetter Fourier Proper Full Shift)) (last : Z → W → StationLetter Fourier Proper Full Shift)
    (fourier : Fourier → Matrix I I F) (proper : Proper → Matrix I I F)
    (ff pp : Full → Matrix I I F) (fc : Full → Y → Matrix I I F) (cut : Full → ℕ) (h : Y → F)
    (H : Y → MvPolynomial V F) (Ashift : Shift → Matrix I I F)
    (shift : Ideal (RingOfIntegers F) → Shift → Matrix I I (MvPolynomial V F))
    (correction lift : Ideal (RingOfIntegers F) → Shift → Matrix I I F)
    (ae : Finset W) (we : W → F) (ce : Matrix I J F) (letr : W → List (StationLetter Fourier Proper Full Shift))
    (E : W → Matrix I J F)
    (grid : Ideal (RingOfIntegers F) → V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1) → F) :


    let c := fun z => left z * right z
    let couplings := fun u => couplingPolynomial (ff u) (pp u) (fc u) (cut u)
    let op := geometricLetter fourier proper couplings h Ashift
    let sample := fun v : Ideal (RingOfIntegers F) =>
      sampledLetter fourier proper couplings H (shift v) (correction v) (lift v)
    let D := fun (_ : Ideal (RingOfIntegers F)) (k : W) => ((E k).map C : Matrix I J (MvPolynomial V F))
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
    (bits : ℕ) (hb : ∀ v, (‖σ v (2 : F)‖⁻¹)^bits ≤ M v)
    (hw : ∀ z k, k ∈ a z → IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w z k))
    (hlft : ∀ z i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (left z i j))
    (hrgt : ∀ z i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (right z i j))
    (hwe : ∀ v k, k ∈ ae → ‖σ v (we k)‖ ≤ M v)
    (hce : ∀ v i j, ‖σ v (ce i j)‖ ≤ M v * M v ^ (r+1))
    (hf : ∀ v u i j, ‖σ v (fourier u i j)‖ ≤ M v)
    (hp : ∀ v u i j, ‖σ v (proper u i j)‖ ≤ M v)
    (hfull : ∀ v u i j, ‖σ v (eval h (couplings u i j))‖ ≤ M v)
    (hh : ∀ v y, eval (x v) (MvPolynomial.map (σ v) (H y)) = σ v (h y))
    (hshift : ∀ v u i j, localPair (M v) (ε v) (σ v (Ashift u i j)) (eval (x v) ((
      (shift v.val u).map (MvPolynomial.map (σ v)) * ((correction v.val u).map (σ v)).map C +
        ((lift v.val u).map (σ v)).map C : Matrix I I (MvPolynomial V (K v))) i j)))
    (he : ∀ v k, k ∈ ae → ∀ i j, ‖σ v (E k i j)‖ ≤ M v)
    (d : ℕ) (hH : ∀ v y, (MvPolynomial.map (σ v) (H y)).totalDegree ≤ d)
    (hcut : ∀ u, (cut u - 1) * d ≤ b)
    (hsamp : ∀ v u i j, (MvPolynomial.map (σ v) (shift v.val u i j)).totalDegree ≤ b)
    (cover : DiscCover F) (q : ℕ) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal) (hne : ∀ v ∈ s, v ≠ ⊥)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)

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
    (target : (Fin t → I) × (Fin t → J) → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hbar : conjEmbedding σ₀ ≠ σ₀)
    (err Umax : ℝ) (realErr : ‖traceVector target - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ err)
    (size : ∀ τ, ‖embeddedArray A τ‖ ≤ Umax)
    (hprop : ∀ v, M v * (ε v * M v ^ r) * (M v * M v ^ (r+1)) ^ zs.length *
      ((M v * M v ^ (r+1)) ^ (zs.length+1)) ^ t ≤ (2 : ℝ)^(-prec))
    (valid : 𝓞 F → Ideal (𝓞 F) → (V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) → F → Prop)
    (select : ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) → ∀ v ∈ s, ∀ i, ∀ x : F, ∃ z,
      z - x ∈ sampleShift q R ((algebraMap (𝓞 F) F a)^t • T v i) ∧ valid a v i z),
    ∃ a ∈ G, a ≠ 0 ∧ (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) ∧ ∃ ξ : F, ∃ data : LocalData fp F ((Fin t → I) × (Fin t → J)) q R,
      ‖traceVector target - rawVector ξ ((algebraMap (𝓞 F) F a)^t • A)‖ ≤
        err + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * Umax ∧
      ∃ lift : Ideal (𝓞 F) → (V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ ((algebraMap (𝓞 F) F a)^t • A)
          lift (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) ∧
        ∀ v ∈ s, ∀ i, valid a v i (lift v i) := by
  intro c couplings op sample D words endpoint poly term nodes A T x hnodes M ε hM hε
    hl hle bits hb hw hlft hrgt hwe hce hf hp hfull hh hshift he d hH hcut hsamp
    cover q e hs hne loc hunit β hβ prec hP G hG gain hden target σ₀ hbar err Umax realErr
    size hprop valid select
  have bounds := fun v : ↥s => rounded_words (σ v) (ultra v) (rounded_integral (σ v))
    a w left right r (hM v) (rounded_denominator (σ v) bits (hb v)) hw hlft hrgt
  refine assemble_cleared_words fp s R K σ hσ ultra hr t b r zs a w c letters last op sample
    ae we ce letr E D grid x hnodes M ε hM hε hl hle (fun v => (bounds v).1)
    (fun v => (bounds v).2) hwe hce
    (fun v => station_letter_pairs (σ v) (x v) fourier proper couplings h H Ashift
      (shift v.val) (correction v.val) (lift v.val) (hε v).le (hf v) (hp v) (hfull v)
      (hh v) (hshift v)) ?_
    (fun v => sampledLetter_map_degree (σ v) fourier proper ff pp fc cut H
      (shift v.val) (correction v.val) (lift v.val) d b (hH v) hcut (hsamp v)) ?_
    ((centered_iff_disc F).mpr cover) q e hs hne loc (fun v => rounded_integral (σ v))
    hunit β hβ prec hP G hG gain hden target σ₀ hbar err Umax realErr size hprop valid select
  · intro v k hk i j
    simp [D, localPair, he v k hk i j, (hε v).le]
  · intro v k hk i j
    simp [D]

end Q484.Tensor
