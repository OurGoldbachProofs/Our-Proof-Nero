import Q484.ExtensionsFull.Point
import Q484.ExtensionsFull.PointCap
import Q484.ExtensionsFull.PointLoss
import Q484.ExtensionsFull.PointMass
namespace Q484.ExtensionsFull
open Q484.General
open Q484.Local Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem controlledPoint {F X W Ξ : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    (places : Finset (Ideal (𝓞 F)))
    (letters : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial W F))
    (k d : ℕ) (coeffMass : ℝ)
    {Core A Rep : Type}
    [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
    {H m N s r bits U₀ M T m₂ size : ℕ}
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (hfamily : ∀ v ∈ places, ∀ (L₀ : List Ξ), L₀.length ≤ k * (3 * 2^k) →
      (∃ t, ∀ q ∈ L₀, ∃ l, boundedLetter m₂ l ∧ encode t l = q) → ∀ i j,
      let p := (L₀.map (letters v)).prod i j
      p.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ coeffMass)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (grid : Ideal (𝓞 F) → W → Fin size → ℤ) (gridBound : ℝ)
    (hgrid : ∀ v ∈ places, ∀ i j, |(grid v i j : ℝ)| ≤ gridBound)
    (v : Ideal (𝓞 F)) (hv : v ∈ places) (node : W → Fin size) (φ : F →ₐ[ℚ] ℂ)
    (fiber : OrbitFiber (m₂ := m₂) (fun l => (letters v l).map (eval (fun i => (grid v i (node i) : F))))
        φ.toRingHom encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B) (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (hrank : ∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r)
    (hcost : r ≤ r₁)
    (Y err scaleBound : ℝ)
    (hb : 0 ≤ bound) (hB₁ : 0 ≤ B₁) (hs : 0 ≤ scaleBound)
    (hmass : 0 ≤ coeffMass)
    :
    let width := ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊
    let P := fun v t z => ((digitsOf t z).map (letters v)).prod
    let poly := fun v t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • P v t (u t j)) + (c t).map C
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let opBound := coeffMass * (max 1 gridBound) ^ d
    ∀ Q : ℝ, 4 ≤ Q → 1 ≤ U → ((waveIndices x).card : ℝ) ≤ Q →
    (Fintype.card X : ℝ) ≤ Q → (r:ℝ) ≤ Q → opBound ≤ Q → B ≤ Q →
    scaleBound ≤ Q → (2:ℝ)^(2*U₀+2*M+T+1) ≤ Q → (2:ℝ)^M ≤ Q →
    k*(3*2^k) ≤ U → (U:ℝ)+1 ≤ Q → m*s ≤ U →
    ∀ Qcore : ℝ, Q ≤ Qcore → (Fintype.card Core : ℝ) ≤ Qcore → B₁ ≤ Qcore → bound ≤ Y → Qcore^(40*U) ≤ Y →
    Q^(4*U)*α ≤ 1 → Q^(40*U)*α ≤ err →
    ∀ a : 𝓞 F, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ scaleBound) →
    let samples := fun v (node : W → Fin size) =>
      algebraMap (𝓞 F) F a • (term v).map (eval (fun i => (grid v i (node i) : F)))
    Q484.TraceFull.RawModel (Fin (Fintype.card Core)) (Fin (Fintype.card Rep))
      H m N s (Fintype.card A) width (Y^10) err ((samples v node).map φ) := by
  intro width P poly term opBound Q hQ hU hw hdim hr hop hBQ hsQ hc hm hlen hUQ hsteps
    Qcore hQQ hcore hB₁Q hby hxy hsmall htol a ha hscale samples
  have hlenQ : ((k*(3*2^k):ℕ):ℝ) ≤ Q :=
    (Nat.cast_le.mpr hlen).trans ((le_add_of_nonneg_right zero_le_one).trans hUQ)
  have hstepsQ : ((m*s+1:ℕ):ℝ) ≤ Q := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left (Nat.cast_le.mpr hsteps) _).trans hUQ
  have hop₀ : 0 ≤ opBound := by unfold opBound; positivity
  have hb₀ : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨hδ,hR⟩ := point_mass Q U k bits U₀ M T (waveIndices x).card (Fintype.card X) r
    opBound B scaleBound α hQ hU hw hdim hr hop₀ hop hb₀ hBQ hs hsQ hc hm hlen hlenQ hα
  refine physical_point places letters k d coeffMass encode hfamily U r₁ x bound B₁ b₁ α B
    out input w c digitsOf u grid gridBound hgrid v hv node φ fiber hB hα hb₁ hk hu hmem
    hrep height hrank hcost (Y^10) err scaleBound hb hB₁ hs hmass ?_ ?_ a ha hscale
  · exact point_cap (hQ.trans hQQ) hU (pointCoreBound (bits := bits) (hQ.trans hQQ) hU (hw.trans hQQ) hcore hB₁ hB₁Q hlen)
      (by positivity) ((hR hsmall).trans (pow_le_pow_left₀ (by linarith : 0 ≤ Q) hQQ 12)) (hdim.trans hQQ) hb hby hxy
  · exact (pointLoss hQ hU hdim hsteps hstepsQ (by positivity) (hR hsmall)
      (by positivity) hδ hα).trans htol

#print axioms controlledPoint
end Q484.ExtensionsFull



