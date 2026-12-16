import Q484.ExtensionsFull.IntegerSelected
import Q484.Upper.PhysicalModel

namespace Q484.ExtensionsFull
open Q484.General
open Q484.Local Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem physical_integer {F X W Ξ : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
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
    (reps : Ideal (𝓞 F) → (W → Fin size) → Finset (F →ₐ[ℚ] ℂ))
    (fiber : ∀ v ∈ places, ∀ (node : W → Fin size) (φ : F →ₐ[ℚ] ℂ), φ ∈ reps v node →
      OrbitFiber (m₂ := m₂) (fun l => (letters v l).map (eval (fun i => (grid v i (node i) : F))))
        φ.toRingHom encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B) (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (hrank : ∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r)
    (hcost : r ≤ r₁)
    (entryBound cap err scaleBound : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hB₁ : 0 ≤ B₁) (hs : 0 ≤ scaleBound)
    (hmass : 0 ≤ coeffMass)
    (hwidth : ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits) :
    let P := fun v t z => ((digitsOf t z).map (letters v)).prod
    let poly := fun v t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • P v t (u t j)) + (c t).map C
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let opBound := coeffMass * (max 1 gridBound) ^ d
    let dim := Fintype.card X
    let δ := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * B)^(k * (3 * 2^k)) * α))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ) +
      scaleBound * (2^M + 2 / (2 : ℝ)^bits) + (2^M + 2 / (2 : ℝ)^bits)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card Core:ℝ) * B₁)^(k * (3 * 2^k)))
    ((dim : ℝ) * bound + 1)^2 * R + coreBound ≤ cap →
    (dim : ℝ) * R * ((dim : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ err →
    ∀ a : 𝓞 F, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ scaleBound) →
    let samples := fun v (node : W → Fin size) =>
      algebraMap (𝓞 F) F a • (term v).map (eval (fun i => (grid v i (node i) : F)))
    ∀ v ∈ places, ∀ node σ, σ ∈ reps v node →
      RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound cap err
        ((samples v node).map σ) := by
  intro P poly term opBound dim δ R coreBound hbudget htol a ha hscale samples v hv node σ hσ
  have hlen (t z) (hz : |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) :
      (digitsOf t z).length ≤ k * (3 * 2^k) := by
    obtain ⟨d',he⟩ := hrep t z hz
    rw [he,List.length_map]
    exact (digitLetters_length m₂ d').le
  exact direct_selected_integer (L:=ℚ) (size:=size) (d:=d)
    ⊤ places letters encode U r₁ x bound B₁ b₁ α B out input w c digitsOf u P
    (fun _ _ _ _ _ => rfl) grid gridBound hgrid reps fiber hB hα hb₁ hk hu hmem hrep height hrank hcost
    entryBound cap err scaleBound coeffMass digits width hb hB₁ hs hmass hwidth hentry hdigits
    hbudget htol (fun v hv t z hz i j => (hfamily v hv _ (hlen t z hz) ⟨t,hmem t z⟩ i j).1)
    (fun v hv t z hz τ i j => (hfamily v hv _ (hlen t z hz) ⟨t,hmem t z⟩ i j).2 τ)
    a (by simp) ha hscale v hv node σ hσ

#print axioms physical_integer
end Q484.ExtensionsFull


