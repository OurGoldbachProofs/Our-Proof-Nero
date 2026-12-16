import Q484.Criterion.JetTrace
import Q484.Criterion.NaturalOriginal

namespace Q484.Criterion
open Q484.Smooth NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

set_option maxHeartbeats 3500000 in
theorem jointJetTrace {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (x : ι → K) (hzero : MvPolynomial.aeval x f = 0)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) (S : Set ((Fin k → Letter ι) → ℤ))
    (primes : Finset ℕ) (aux L D : ℕ) (hL : 0 < L)
    (hnodes : L ≤ sampledIndex S primes aux ^ D) {F A : Type} [Field F] [NumberField F]
    (H₀ n₀ N₀ s₀ copies : ℕ) [NeZero N₀] [Nonempty (sliceData H₀ n₀ N₀ s₀)] (hcopies : 0 < copies)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (places : Finset (Ideal (𝓞 F))) (G : Ideal (𝓞 F)) (bound : 𝓞 F → Prop)
    (original : SlicePaths H₀ n₀ N₀ s₀ copies → F)
    (T : Ideal (𝓞 F) → (ι → Fin L) → SlicePaths H₀ n₀ N₀ s₀ copies → F)
    (model : 𝓞 F → Ideal (𝓞 F) → (ι → Fin L) → F → EuclideanSpace ℂ (SlicePaths H₀ n₀ N₀ s₀ copies))
    (eps₀ B₀ err₀ : ℝ)
    (validBound : Ideal (𝓞 F) → (ι → Fin L) → F → Prop)
    (joint : ∃ a ∈ G, a ≠ 0 ∧ bound a ∧ ∃ ξ : F,
      ∃ data : LocalData (MvPolynomial.aeval x f) F (SlicePaths H₀ n₀ N₀ s₀ copies) q R,
      ‖traceVector (identityPower (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies ∘
        sliceEntries H₀ n₀ N₀ s₀ copies) - rawVector ξ ((algebraMap (𝓞 F) F a)^copies • original)‖ ≤
        Real.sqrt (Fintype.card (SlicePaths H₀ n₀ N₀ s₀ copies)) * (copies * eps₀ * (1 + eps₀) ^ copies) +
        Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
          (Real.sqrt (Fintype.card (SlicePaths H₀ n₀ N₀ s₀ copies)) * B₀ ^ copies) ∧
      ∃ lift : Ideal (𝓞 F) → (ι → Fin L) → F,
        data.X = rawTraceArray places (fun _ => Finset.univ) ξ
          ((algebraMap (𝓞 F) F a)^copies • original) lift
          (fun v i => (algebraMap (𝓞 F) F a)^copies • T v i) ∧
        ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) ((algebraMap (𝓞 F) F a)^copies • T v i) -
          model a v i (lift v i)‖ ≤ err₀ ∧ validBound v i (lift v i))
    (P : ((ChainEntries (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies) → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt (identityPower (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies) P diam delta)
    (s : Finset A) (cost u len : A → ℝ) (C H γ ε scale data ideal δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (hY : (copies : ℝ) * ideal ≤ P (identityPower (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies))
    {Systems σ Terms J : Type} [Fintype Terms] [Nonempty Terms] [Nonempty Systems]
    (degree r : ℕ)
    (hprecision : m ≤ r*degree)
    (weights : Terms → MvPolynomial σ ℤ) (entries : Terms → J → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower copies weights entries x).totalDegree ≤ degree)
    (coord : ChainEntries (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies → Fin copies → J)
    (φ : Systems → (((i : ChainSites (n₀*s₀)) → siteBasis (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies i) → ℂ) → ℝ)
    (χ : Systems → ∀ n : ℕ, (((i : ChainSites (n₀*s₀)) → Fin n → siteBasis (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum (siteBasis (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies) (PairedIndex r degree Terms) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies i)
      (Fin (n * k + 1)) (χ b n))
    (base : ℝ) (hdiam : 0 < diam) (hbase : 0 ≤ base)
    (ho : diam * (log (Fintype.card (PairedIndex r degree Terms)) / log 2) ≤ overhead)
    (hbaseEq : base = (copies : ℝ) * ∑ i ∈ s, cost i)
    (hP : ∀ Y, P Y = ⨆ b, diam * (log (φ b (grouped (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies Y)) / log 2))
    (b₀ : ℝ)
    (mass loss : ℝ) (hmass : 0 ≤ mass)
    (network : ∀ d ∈ G, d ≠ 0 → bound d →
      ∀ lift : Ideal (𝓞 F) → (ι → Fin L) → F,
      (∀ v ∈ places, ∀ i, validBound v i (lift v i)) →
      let images := fun v i => (WithLp.toLp 2 (fun j =>
        model d v i (lift v i) ((sliceStreams H₀ n₀ N₀ s₀ copies).symm j)) :
        EuclideanSpace ℂ (StationStreams (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies))
      ∃ digitsRe digitsIm : σ → Fin (2*r+1) → ℤ,
      ∃ p : PairedIndex r degree Terms → J → ℂ[X], ∃ e : PairedIndex r degree Terms → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × Terms, ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × Terms, ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (coord ((groupLegs (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies).symm j) i)).eval z)) /
        log 2) ≤ base) ∧
    (∀ j : StationStreams (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies,
      let Q := shiftedNetwork (networkPower copies weights entries
        (coord (streamEntries (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass) ∧
    (‖(∑ v ∈ places, ∑ i, images v i) - traceVector (fun j =>
      let z := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
        (networkPower copies weights entries (coord (streamEntries (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies j)))
      (z + star z).re)‖ ≤ loss))
    (htail : loss + Real.sqrt (Fintype.card (StationStreams (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies)) *
      (2 * mass / (2 : ℝ)^m) ≤ b₀)
    (herr : Real.sqrt (Fintype.card (SlicePaths H₀ n₀ N₀ s₀ copies)) * (copies * eps₀ * (1 + eps₀) ^ copies) +
        Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
          (Real.sqrt (Fintype.card (SlicePaths H₀ n₀ N₀ s₀ copies)) * B₀ ^ copies) + (∑ _v ∈ places, ∑ _i : ι → Fin L, err₀) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ P (identityPower (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies) + diam * (Real.log (Fintype.card (ChainEntries (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (P (identityPower (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies) + diam * (Real.log (Fintype.card (ChainEntries (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (copies : ℝ) * γ / 2) :
    ∃ N : ℕ, 0 < N ∧ N ≤ sampledIndex S primes aux ^ D ∧
      Nonempty (TraceData (MvPolynomial.aeval x f) (equationSpace ℂ S) Φ
        (fun _ : Option (ι → Fin N) => 1)
        (fun i => MvPolynomial.aeval (gridPoint a i) f) (gridJet k τ U f a) none
        ((2:ℝ)^((sampledIndex S primes aux)^4))⁻¹) := by
  obtain ⟨d,hd,hdne,hbound,ξ,lift,B,hX,ha,he,hvalid⟩ := naturalOriginalBound
    (MvPolynomial.aeval x f) H₀ n₀ N₀ s₀ copies q R places G bound original T model eps₀ B₀ err₀ validBound joint
  obtain ⟨digitsRe,digitsIm,p,e,hp,hz,hstar,main,hcoeff,happrox⟩ :=
    network d hd hdne hbound lift hvalid
  have hc : 0 < (copies : ℝ) := by exact_mod_cast hcopies
  let target := identityPower (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies
  have heq : P target = (copies : ℝ) * (P target / copies) :=
    by field_simp
  have hi : ideal ≤ P target / copies := (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans hY)
  unfold target at heq
  rw [heq] at size small
  exact jetTrace τ U a f x hzero Φ S primes aux L D hL hnodes
    (n₀*s₀) (Fintype.card (sliceData H₀ n₀ N₀ s₀)) copies Fintype.card_pos
    m q hm hq R frac B places ξ _ lift _ hX P diam delta cmp
    s cost u len C H γ ε scale data (P target / copies) δ hstep hu hlen hγ hdim hgap
    (hideal.trans hi) hslack overhead tol Dhalf hD hq' heq degree r digitsRe digitsIm
    hprecision weights entries h p e hp hz hstar coord φ χ mult sumSites powSites base
    hdiam hbase ho main hbaseEq hP _ (fun _ _ => err₀) _ b₀ ha he mass loss hmass
    hcoeff happrox htail herr htol hsmall size small budget

end Q484.Criterion

