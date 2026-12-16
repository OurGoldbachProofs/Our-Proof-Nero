import Q484.ExtensionsFull.UniformPoint
import Q484.ExtensionsFull.LetterMassWord
namespace Q484.ExtensionsFull
open Q484.General Q484.Scales Filter Q484.TraceFull
open Q484.Local Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem uniformFromLetter {seq deg : ℕ → ℕ} (h : PaperScale seq deg) (k : ℕ)
    (a₀ E target Ecore : ℝ) (ha₀ : 0 < a₀) (hE : 0 ≤ E) :
    ∀ᶠ j in atTop,
    let level := seq j
    let U := auxU k level
    let radius := smoothR level
    let prec := precision a₀ level (deg j)
    let Q := (2:ℝ)^(prec * radius^E)
    let Qcore := (2:ℝ)^(prec * radius^(max E Ecore))
    let Y := (2:ℝ)^(level^10)
    let err := (2:ℝ)^(-(prec * radius^target))
    let tol := (2:ℝ)^(-3*prec*radius^(max E target + 2))
    let α := tol + tol
    ∀ {F X W Ξ : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    (places : Finset (Ideal (𝓞 F)))
    (letters : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial W F))
    (d : ℕ) (coeffMass : ℝ)
    {Core A Rep : Type}
    [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
    {H m N s r bits U₀ M T m₂ size : ℕ}
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (single : ∀ v ∈ places, ∀ t l, boundedLetter m₂ l → ∀ i j,
      let p := letters v (encode t l) i j
      p.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ coeffMass)
    (r₁ : ℕ) (x bound B₁ b₁ B : ℝ)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (grid : Ideal (𝓞 F) → W → Fin size → ℤ) (gridBound : ℝ)
    (hgrid : ∀ v ∈ places, ∀ i j, |(grid v i j : ℝ)| ≤ gridBound)
    (v : Ideal (𝓞 F)) (hv : v ∈ places) (node : W → Fin size) (φ : F →ₐ[ℚ] ℂ)
    (fiber : OrbitFiber (m₂ := m₂) (fun l => (letters v l).map (eval (fun i => (grid v i (node i) : F))))
        φ.toRingHom encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hb₁ : (1+(Fintype.card X:ℝ)*coeffMass)^(k*(3*2^k)) * (max 1 gridBound)^(k*(3*2^k)*d) + α + α ≤ B) (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (hrank : ∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r)
    (hcost : r ≤ r₁)
    (scaleBound : ℝ)
    (hb : 0 ≤ bound) (hB₁ : 0 ≤ B₁) (hs : 0 ≤ scaleBound)
    (hmass : 0 ≤ coeffMass),
    let width := ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊
    let P := fun v t z => ((digitsOf t z).map (letters v)).prod
    let poly := fun v t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • P v t (u t j)) + (c t).map C
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let opBound := (1+(Fintype.card X:ℝ)*coeffMass)^(k*(3*2^k)) * (max 1 gridBound)^(k*(3*2^k)*d)
    1 ≤ U → ((waveIndices x).card : ℝ) ≤ Q →
    (Fintype.card X : ℝ) ≤ Q → (r:ℝ) ≤ Q → opBound ≤ Q → B ≤ Q →
    scaleBound ≤ Q → (2:ℝ)^(2*U₀+2*M+T+1) ≤ Q → (2:ℝ)^M ≤ Q →
    k*(3*2^k) ≤ U → (U:ℝ)+1 ≤ Q → m*s ≤ U →
    (Fintype.card Core : ℝ) ≤ Qcore → B₁ ≤ Qcore → bound ≤ Y →
    ∀ a : 𝓞 F, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ scaleBound) →
    let samples := fun v (node : W → Fin size) =>
      algebraMap (𝓞 F) F a • (term v).map (eval (fun i => (grid v i (node i) : F)))
    Q484.TraceFull.RawModel (Fin (Fintype.card Core)) (Fin (Fintype.card Rep))
      H m N s (Fintype.card A) width ((2:ℝ)^(level^11)) err ((samples v node).map φ) := by
  filter_upwards [uniformPoint h k a₀ E target Ecore ha₀ hE] with j run
  intro level U radius prec Q Qcore Y err tol α F X W Ξ _ _ _ _ places letters d coeffMass
    Core A Rep _ _ _ _ _ _ H m N s r bits U₀ M T m₂ size encode single r₁ x bound B₁ b₁ B out input w c
    digitsOf u grid gridBound hgrid v hv node φ fiber hB hb₁ hk hu hmem hrep height hrank hcost
    scaleBound hb hB₁ hs hmass width P poly term opBound hU hw hdim hr hop hBQ hsQ hc hm hlen
    hUQ hsteps hcore hB₁Q hby a ha hscale samples
  refine run places letters (k*(3*2^k)*d) ((1+(Fintype.card X:ℝ)*coeffMass)^(k*(3*2^k)))
    encode ?_ r₁ x bound B₁ b₁ B out input w c digitsOf u grid gridBound hgrid v hv node φ
    fiber hB hb₁ hk hu hmem hrep height hrank hcost scaleBound hb hB₁ hs (by positivity)
    hU hw hdim hr hop hBQ hsQ hc hm hlen hUQ hsteps hcore hB₁Q hby a ha hscale
  intro v hv L hlen had i j
  obtain ⟨t,ht⟩ := had
  have boundWord (τ : F →ₐ[ℚ] ℂ) := letterMassWord τ.toRingHom (letters v) L (d := d)
    hmass hlen (by
      intro q hq i j
      obtain ⟨l,hl,rfl⟩ := ht q hq
      exact ⟨(single v hv t l hl i j).1,(single v hv t l hl i j).2 τ⟩) i j
  exact ⟨(boundWord φ).1,fun τ => (boundWord τ).2⟩

#print axioms uniformFromLetter
end Q484.ExtensionsFull
