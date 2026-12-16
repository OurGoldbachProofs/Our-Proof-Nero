import Q484.Tensor.ClearedStations
import Q484.Criterion.TowerGain

namespace Q484.Tensor
open IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

theorem shift_pair_of_error {K : Type*} [NormedField K] (m prec : ℝ)
    (hm : 0 ≤ m) (hp : 0 ≤ prec)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {a b : K} (ha : ‖a‖ ≤ (2 : ℝ)^m)
    (he : ‖a - b‖ ≤ (2 : ℝ)^(-(30 * prec))) :
    localPair ((2 : ℝ)^m) ((2 : ℝ)^(-(30 * prec))) a b := by
  refine ⟨ha, ?_, he⟩
  have hd : ‖b - a‖ ≤ (2 : ℝ)^m := by
    rw [norm_sub_rev]
    exact he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  simpa using (ultra (b - a) a).trans (max_le hd ha)

set_option maxHeartbeats 1800000 in
theorem assemble_tower_stations {P : Type*} [Field P] (fp : P) {F I J V Z W Fourier Proper Full Shift Y J₀ : Type} [Field F] [NumberField F]
    [Fintype J₀] [Fintype Y] [Fintype J] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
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
    (m prec : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)
    (hl : ∀ z k, k ∈ a z → (letters z k).length ≤ r)
    (hle : ∀ k ∈ ae, (letr k).length ≤ r)
    (bits : ℕ) (hb : ∀ v, (‖σ v (2 : F)‖⁻¹)^bits ≤ ((2 : ℝ)^m))
    (hw : ∀ z k, k ∈ a z → IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w z k))
    (hlft : ∀ z i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (left z i j))
    (hrgt : ∀ z i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (right z i j))
    (hwe : ∀ v k, k ∈ ae → ‖σ v (we k)‖ ≤ ((2 : ℝ)^m))
    (hce : ∀ v i j, ‖σ v (ce i j)‖ ≤ ((2 : ℝ)^m) * ((2 : ℝ)^m) ^ (r+1))
    (hf : ∀ v u i j, ‖σ v (fourier u i j)‖ ≤ ((2 : ℝ)^m))
    (hp : ∀ v u i j, ‖σ v (proper u i j)‖ ≤ ((2 : ℝ)^m))
    (hfull : ∀ v u i j, ‖σ v (eval h (couplings u i j))‖ ≤ ((2 : ℝ)^m))
    (hh : ∀ v y, eval (x v) (MvPolynomial.map (σ v) (H y)) = σ v (h y))
    (horig : ∀ v u i j, ‖σ v (Ashift u i j)‖ ≤ (2 : ℝ)^m)
    (hshift : ∀ v u i j, ‖σ v (Ashift u i j) - eval (x v) ((
      (shift v.val u).map (MvPolynomial.map (σ v)) * ((correction v.val u).map (σ v)).map C +
        ((lift v.val u).map (σ v)).map C : Matrix I I (MvPolynomial V (K v))) i j)‖ ≤ (2 : ℝ)^(-(30 * prec)))
    (he : ∀ v k, k ∈ ae → ∀ i j, ‖σ v (E k i j)‖ ≤ ((2 : ℝ)^m))
    (d : ℕ) (hH : ∀ v y, (MvPolynomial.map (σ v) (H y)).totalDegree ≤ d)
    (hcut : ∀ u, (cut u - 1) * d ≤ b)
    (hsamp : ∀ v u i j, (MvPolynomial.map (σ v) (shift v.val u i j)).totalDegree ≤ b)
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
    (hden : ∀ i j, IdealClears G ((words.prod * endpoint) i j))
    (target : (Fin t → I) × (Fin t → J) → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hbar : conjEmbedding σ₀ ≠ σ₀)
    (err Umax : ℝ) (realErr : ‖traceVector target - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ err)
    (size : ∀ τ, ‖embeddedArray A τ‖ ≤ Umax)
    (budget : m * ((r : ℝ) + 2) * ((zs.length : ℝ) + (zs.length + 1 : ℝ) * t + 1) ≤ 29 * prec)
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
  intro c couplings op sample D words endpoint poly term nodes A T x hnodes m prec hm hprec
    hl hle bits hb hw hlft hrgt hwe hce hf hp hfull hh horig hshift he d hH hcut hsamp
    cover q ht hs hne loc hunit hnorm G hG gain hden target σ₀ hbar err Umax realErr
    size budget valid select
  obtain ⟨e, β, hβ, hP, hg⟩ := towerGain p place hplace s hs ht prec _ hprec gain K σ hnorm
  refine assemble_cleared_stations fp s R K σ hσ ultra hr t b r zs a w left right letters last
    fourier proper ff pp fc cut h H Ashift shift correction lift ae we ce letr E grid
    x hnodes (fun _ => (2 : ℝ)^m) (fun _ => (2 : ℝ)^(-(30 * prec)))
    (fun _ => Real.one_le_rpow (by norm_num) hm) (fun _ => by positivity)
    hl hle bits hb hw hlft hrgt hwe hce hf hp hfull hh
    (fun v u i j => shift_pair_of_error m prec hm hprec (ultra v) (horig v u i j) (hshift v u i j))
    he d hH hcut hsamp
    cover q e hs hne loc hunit β hβ prec hP G hG hg hden target σ₀ hbar err Umax realErr
    size (fun _ => propagated_residual m prec r zs.length t hm hprec budget) valid select

end Q484.Tensor
