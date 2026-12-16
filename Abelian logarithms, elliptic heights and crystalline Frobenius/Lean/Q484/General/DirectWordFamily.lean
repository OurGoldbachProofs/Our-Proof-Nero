import Q484.General.CorrectedWordFamily
namespace Q484.General
open Q484.Local Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem direct_word_family {F L X Core A Rep W Ξ : Type}
    [Field F] [NumberField F] [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ]
    [Fintype X] [DecidableEq X] [Fintype Core] [DecidableEq Core]
    [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
    {H m N s r bits U₀ M T k m₂ d size : ℕ}
    (G : Ideal (𝓞 F)) (places : Finset (Ideal (𝓞 F)))
    (letters : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial W F))
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (P : Ideal (𝓞 F) → Fin (m*s) × Bool → ℤ → Matrix X X (MvPolynomial W F))
    (hraw : ∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      P v t z = ((digitsOf t z).map (letters v)).prod)
    (fiber : ∀ v ∈ places, ∀ (node : W → Fin size) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (letters v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B) (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (hrank : ∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r)
    (hcost : r ≤ r₁)
    (entryBound cap err scaleBound coeffMass : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hB₁ : 0 ≤ B₁) (hs : 0 ≤ scaleBound)
    (hmass : 0 ≤ coeffMass)
    (hwidth : ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits) :
    let poly := fun v t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • P v t (u t j)) + (c t).map C
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let opBound := coeffMass * (max 1 (size : ℝ)) ^ d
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
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ i l,
      (P v t z i l).totalDegree ≤ d) →
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ (τ : F →ₐ[ℚ] ℂ) i l,
      ∑ e ∈ (P v t z i l).support,
        ‖τ ((P v t z i l).coeff e)‖ ≤ coeffMass) →
    ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ scaleBound) →
      ∀ v ∈ places, ∀ (node : W → Fin size) (φ : F →ₐ[L] ℂ),
        RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound cap err
          ((algebraMap (𝓞 F) F a • (term v).map (eval (fun i => ((node i).val : F)))).map φ) := by
  intro poly term opBound dim δ R coreBound hbudget htol hd hm a ha hne hscale v hv node φ
  have hone : (1 : Matrix X X F).map (C : F →+* MvPolynomial W F) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  have hzero (τ : F →+* ℂ) : (0 : Matrix X X F).map τ = 0 := by ext; simp
  have hzeroC : (0 : Matrix X X F).map (C : F →+* MvPolynomial W F) = 0 := by ext; simp
  have hshear {D : Type} (A : Matrix X X D) : waveShear (Equiv.refl X) A = A := rfl
  have run := corrected_word_family (L:=L) (size:=size) (d:=d) (liftRank:=0) (n:=1) (rows:=0)
    G places (letters v) encode U r₁ x bound B₁ b₁ α B out input w c digitsOf u
    (fun _ => Equiv.refl X) 1 (P v) (fun _ _ _ => 0) (hraw v hv) (fiber v hv)
    hB hα hb₁ hk hu hmem hrep height hrank (by intros; rw [hzero, Matrix.rank_zero])
    (by decide) (by simp) (by simpa using hcost)
    entryBound cap err scaleBound coeffMass 0 digits width hb hB₁ hs hmass le_rfl
    hwidth hentry hdigits
  simp only [hshear, hone, hzeroC, Matrix.mul_one, add_zero] at run
  exact run hbudget htol (fun _ _ => hd v hv) (fun _ _ => hm v hv)
    (by intros; simp) a ha hne hscale v hv node φ
end Q484.General


