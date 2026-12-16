import Q484.General.RankWordRegister
import Q484.ExtensionsFull.IntegerGlobal
import Q484.Criterion.RankWordBudget
namespace Q484.ExtensionsFull
open Q484.General
open Q484.Local Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem corrected_selected_integer {F L X Core A Rep W Ξ : Type}
    [Field F] [NumberField F] [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ]
    [Fintype X] [DecidableEq X] [Fintype Core] [DecidableEq Core]
    [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
    {H m N s n rows r liftRank bits U₀ M T k m₂ d size : ℕ}
    (G : Ideal (𝓞 F)) (places : Finset (Ideal (𝓞 F)))
    (letters : Ξ → Matrix X X (MvPolynomial W F))
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (π : Ideal (𝓞 F) → Equiv.Perm X) (correction : Matrix X X F)
    (raw : Fin (m*s) × Bool → ℤ → Matrix X X (MvPolynomial W F))
    (lift : Ideal (𝓞 F) → Fin (m*s) × Bool → ℤ → Matrix X X F)
    (hraw : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      raw t z = ((digitsOf t z).map letters).prod)
    (grid : Ideal (𝓞 F) → W → Fin size → ℤ) (gridBound : ℝ)
    (hgrid : ∀ v ∈ places, ∀ i j, |(grid v i j : ℝ)| ≤ gridBound)
    (reps : Ideal (𝓞 F) → (W → Fin size) → Finset (F →ₐ[L] ℂ))
    (fiber : ∀ v ∈ places, ∀ (node : W → Fin size) (φ : F →ₐ[L] ℂ), φ ∈ reps v node →
      OrbitFiber (m₂ := m₂) (fun l => (letters l).map (eval (fun i => (grid v i (node i) : F))))
        φ.toRingHom encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B) (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (hrank : ∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r)
    (hlrank : ∀ v ∈ places, ∀ τ : F →+* ℂ, ∀ t j, j ∈ waveIndices x →
      ((lift v t (u t j)).map τ).rank ≤ liftRank)
    (hn : 0 < n) (hcorrection : (1 - correction).rank * n ≤ 2 * rows * Fintype.card X)
    (hcost : (r + (waveIndices x).card * liftRank) * n + 2 * rows * Fintype.card X ≤ r₁ * n)
    (entryBound cap err scaleBound coeffMass liftBound : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hB₁ : 0 ≤ B₁) (hs : 0 ≤ scaleBound)
    (hmass : 0 ≤ coeffMass) (hlb : 0 ≤ liftBound)
    (hwidth : ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits) :
    let shift := fun v t z => waveShear (π v) (raw t z)
    let corr := fun (v : Ideal (𝓞 F)) (_ : Fin (m*s) × Bool) (_ : ℤ) => waveShear (π v) correction
    let op := fun v t z => shift v t z * (corr v t z).map C + (lift v t z).map C
    let poly := fun v t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • op v t (u t j)) + (c t).map C
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let opBound := coeffMass * (max 1 gridBound) ^ d + liftBound
    let dim := Fintype.card X
    let δ := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * B)^(k * (3 * 2^k)) * α + 0))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ) +
      scaleBound * (2^M + 2 / (2 : ℝ)^bits) + (2^M + 2 / (2 : ℝ)^bits)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card Core:ℝ) * B₁)^(k * (3 * 2^k)))
    ((dim : ℝ) * bound + 1)^2 * R + coreBound ≤ cap →
    (dim : ℝ) * R * ((dim : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ err →
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ i l,
      ((shift v t z * (corr v t z).map C : Matrix X X (MvPolynomial W F)) i l).totalDegree ≤ d) →
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ (τ : F →ₐ[ℚ] ℂ) i l,
      ∑ e ∈ ((shift v t z * (corr v t z).map C : Matrix X X (MvPolynomial W F)) i l).support,
        ‖τ (((shift v t z * (corr v t z).map C : Matrix X X (MvPolynomial W F)) i l).coeff e)‖ ≤ coeffMass) →
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ (τ : F →ₐ[ℚ] ℂ) i l, ‖τ (lift v t z i l)‖ ≤ liftBound) →
    ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ scaleBound) →
      ∀ v ∈ places, ∀ (node : W → Fin size) (φ : F →ₐ[L] ℂ), φ ∈ reps v node →
        RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound cap err
          ((algebraMap (𝓞 F) F a • (term v).map (eval (fun i => (grid v i (node i) : F)))).map φ) := by
  intro shift corr op poly term opBound dim δ R coreBound hbudget htol hd hm hl
  obtain ⟨R',δ',core',hd',hop,hro,hri,he,hR,hc,hcore,hbgt,hleft,hright,hcap,htol'⟩ :=
    rankWordBudget x opBound scaleBound bound B₁ B α cap err bits U₀ M T r k dim
      (Fintype.card Core) (m*s) (by unfold opBound; positivity) hs hb hB₁
      (zero_le_one.trans hB) hα hbudget htol
  intro a _ _ ha v hv node φ hφ
  have heq : poly v = fun t => (∑ j ∈ waveIndices x,
      (C (w t j) : MvPolynomial W F) •
        (waveShear (π v) ((digitsOf t (u t j)).map letters).prod * (waveShear (π v) correction).map C +
          (lift v t (u t j)).map C)) + (c t).map C := by
    funext t
    refine congrArg (fun P => P + (c t).map (C : F →+* MvPolynomial W F))
      (Finset.sum_congr rfl ?_)
    intro j hj
    unfold op shift corr
    rw [hraw t _ (hu t j hj)]
  unfold term
  rw [heq]
  refine rank_word_register_model (liftRank := liftRank) letters encode U r₁ x bound B₁ b₁ α B
    φ.toRingHom (fun i => (grid v i (node i) : F)) (algebraMap (𝓞 F) F a)
    out input w c digitsOf u (π v) correction (lift v) (fiber v hv node φ hφ)
    hB hα hb₁ hk hu hmem hrep height R' δ' opBound scaleBound hd' hB₁
    (hlrank v hv φ.toRingHom) (ha (φ.restrictScalars ℚ)) ?_ hop hro hri he
    core' cap entryBound cap digits width hb hR hc hcore (fun t => hrank t φ.toRingHom)
    hn hcorrection hcost hwidth hbgt hleft hright hcap hentry hdigits err htol'
  intro t j hj i l
  have heval := corrected_sample_op_integer x u (shift v) (corr v) (lift v) hu
    (hd v hv) (hm v hv) (hl v hv) (grid v) gridBound (hgrid v hv) node φ t j hj i l
  unfold shift corr at heval
  rw [hraw t _ (hu t j hj)] at heval
  exact heval

theorem direct_selected_integer {F L X Core A Rep W Ξ : Type}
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
    (grid : Ideal (𝓞 F) → W → Fin size → ℤ) (gridBound : ℝ)
    (hgrid : ∀ v ∈ places, ∀ i j, |(grid v i j : ℝ)| ≤ gridBound)
    (reps : Ideal (𝓞 F) → (W → Fin size) → Finset (F →ₐ[L] ℂ))
    (fiber : ∀ v ∈ places, ∀ (node : W → Fin size) (φ : F →ₐ[L] ℂ), φ ∈ reps v node →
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
    (entryBound cap err scaleBound coeffMass : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hB₁ : 0 ≤ B₁) (hs : 0 ≤ scaleBound)
    (hmass : 0 ≤ coeffMass)
    (hwidth : ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits) :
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
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ i l,
      (P v t z i l).totalDegree ≤ d) →
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ (τ : F →ₐ[ℚ] ℂ) i l,
      ∑ e ∈ (P v t z i l).support,
        ‖τ ((P v t z i l).coeff e)‖ ≤ coeffMass) →
    ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ scaleBound) →
      ∀ v ∈ places, ∀ (node : W → Fin size) (φ : F →ₐ[L] ℂ), φ ∈ reps v node →
        RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound cap err
          ((algebraMap (𝓞 F) F a • (term v).map (eval (fun i => (grid v i (node i) : F)))).map φ) := by
  intro poly term opBound dim δ R coreBound hbudget htol hd hm a ha hne hscale v hv node φ hφ
  have hone : (1 : Matrix X X F).map (C : F →+* MvPolynomial W F) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  have hzero (τ : F →+* ℂ) : (0 : Matrix X X F).map τ = 0 := by ext; simp
  have hzeroC : (0 : Matrix X X F).map (C : F →+* MvPolynomial W F) = 0 := by ext; simp
  have hshear {D : Type} (A : Matrix X X D) : waveShear (Equiv.refl X) A = A := rfl
  have run := corrected_selected_integer (L:=L) (size:=size) (d:=d) (liftRank:=0) (n:=1) (rows:=0)
    G places (letters v) encode U r₁ x bound B₁ b₁ α B out input w c digitsOf u
    (fun _ => Equiv.refl X) 1 (P v) (fun _ _ _ => 0) (hraw v hv)
    (fun _ => grid v) gridBound (fun _ _ => hgrid v hv)
    (fun _ => reps v) (fun _ _ => fiber v hv)
    hB hα hb₁ hk hu hmem hrep height hrank (by intros; rw [hzero, Matrix.rank_zero])
    (by decide) (by simp) (by simpa using hcost)
    entryBound cap err scaleBound coeffMass 0 digits width hb hB₁ hs hmass le_rfl
    hwidth hentry hdigits
  simp only [hshear, hone, hzeroC, Matrix.mul_one, add_zero] at run
  exact run hbudget htol (fun _ _ => hd v hv) (fun _ _ => hm v hv)
    (by intros; simp) a ha hne hscale v hv node φ hφ

end Q484.ExtensionsFull
