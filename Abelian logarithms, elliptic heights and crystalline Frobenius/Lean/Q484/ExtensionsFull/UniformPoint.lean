import Q484.ExtensionsFull.Controlled
import Q484.ExtensionsFull.ActualLetter
import Q484.ExtensionsFull.Rebalance
import Q484.ExtensionsFull.PointScales

namespace Q484.ExtensionsFull
open Q484.General Q484.Scales Filter Q484.TraceFull
open Q484.Local Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem uniformPoint {seq deg : ℕ → ℕ} (h : PaperScale seq deg) (k : ℕ)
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
    (hfamily : ∀ v ∈ places, ∀ (L₀ : List Ξ), L₀.length ≤ k * (3 * 2^k) →
      (∃ t, ∀ q ∈ L₀, ∃ l, boundedLetter m₂ l ∧ encode t l = q) → ∀ i j,
      let p := (L₀.map (letters v)).prod i j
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
    (hB : 1 ≤ B) (hb₁ : coeffMass * (max 1 gridBound)^d + α + α ≤ B) (hk : 0 < k)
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
    let opBound := coeffMass * (max 1 gridBound) ^ d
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
  filter_upwards [pointScales h k a₀ E target,pointScales h k a₀ (max E Ecore) target,
    h.m_top.eventually (eventually_ge_atTop 2),h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with j absorb absorbCore hm₀ hd₀ hr₀
  intro level U radius prec Q Qcore Y err tol α F X W Ξ _ _ _ _ places letters d coeffMass
    Core A Rep _ _ _ _ _ _ H m N s r bits U₀ M T m₂ size encode hfamily r₁ x bound B₁ b₁ B out input w c
    digitsOf u grid gridBound hgrid v hv node φ fiber hB hb₁ hk hu hmem hrep height hrank hcost
    scaleBound hb hB₁ hs hmass width P poly term opBound hU hw hdim hr hop hBQ hsQ hc hm hlen
    hUQ hsteps hcore hB₁Q hby a ha hscale samples
  have hp : 2 ≤ prec := by
    unfold prec precision
    exact (show (2:ℝ) ≤ level by exact_mod_cast hm₀).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast hd₀) (by positivity)))
  have hQ : 4 ≤ Q := by
    have he := hp.trans (le_mul_of_one_le_right (by linarith : 0 ≤ prec)
      (Real.one_le_rpow (show 1 ≤ radius from hr₀) hE))
    exact (by norm_num : (4:ℝ) ≤ (2:ℝ)^(2:ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
  have hα : 0 ≤ α := by unfold α tol; positivity
  have hsmall : α ≤ (2:ℝ)^(-(prec * radius^(max E target + 2))) := by
    have he : 2 ≤ prec * radius^(max E target + 2) :=
      hp.trans (le_mul_of_one_le_right (by linarith : 0 ≤ prec)
        (Real.one_le_rpow (show 1 ≤ radius from hr₀) (by linarith [le_max_left E target])))
    unfold α tol
    rw [← mul_two]
    calc
      _ = (2:ℝ)^(-3*prec*radius^(max E target + 2) + 1) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [he])
  obtain ⟨hxy,hcap,absorbErr⟩ := absorb
  obtain ⟨hs₁,hs₂⟩ := absorbErr α hα hsmall
  have hQQ : Q ≤ Qcore := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ radius from hr₀) (le_max_left E Ecore)) (by linarith : 0 ≤ prec))
  have stable := rebalance fiber (actual_letter_bound (m := m) (s := s) (m₂ := m₂)
    places letters k d coeffMass hk encode hfamily grid gridBound hgrid v hv node φ)
  have result := controlledPoint places letters k d coeffMass encode hfamily U r₁ x bound B₁ (opBound + α) α B
    out input w c digitsOf u grid gridBound hgrid v hv node φ stable hB hα hb₁ hk hu hmem hrep
    height hrank hcost Y err scaleBound hb hB₁ hs hmass Q hQ hU hw hdim hr hop hBQ hsQ hc hm
    hlen hUQ hsteps Qcore hQQ hcore hB₁Q hby absorbCore.1 hs₁ hs₂ a ha hscale
  obtain ⟨b₀,c₀,r₀,l₀,y₀,hb₀,hc₀,he,hr',hl',hy,eq⟩ := result
  exact ⟨b₀,c₀,r₀,l₀,y₀,fun i j t p q => (hb₀ i j t p q).trans hcap,hc₀,
    fun i j p q => (he i j p q).trans hcap,fun i j => (hr' i j).trans hcap,
    fun i j => (hl' i j).trans hcap,hy,eq⟩

#print axioms uniformPoint
end Q484.ExtensionsFull


