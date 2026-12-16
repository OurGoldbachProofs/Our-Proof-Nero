import Q484.General.WeightedCosetFiber
import Q484.General.WeightedGridRegister
import Q484.General.MixedDiscardRank
namespace Q484.General
open Q484.Local
open Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 8192
variable {F X W : Type} [Field F] [Fintype X] [DecidableEq X]
  {H m N s : ℕ}
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
theorem mixed_coset_grid_register_model {Ξ Ω ι I D K : Type} [DecidableEq I] [Field K] (σ : F →+* K)
    {n rows r liftRank bits U₀ M T : ℕ} {k m₂ size degree : ℕ}
    {σ₀ D₁ κ W₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype D₁] [DecidableEq D₁] [Fintype κ] [DecidableEq κ] [Fintype W₁] [DecidableEq W₁]
    {k₃ J d₀ N₁ n₀ a₁ r₂ : ℕ} [NeZero N₁] {full : Finset σ₀}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N₁ * q i)]
    (g : CosetInputs Ω X D₁ κ W₁ k₃ m₂ J d₀ N₁ full q)
    (Z : Ω → Matrix X X F) (S : Finset ι) (f : Ξ → ι → Ω)
    (weight : Ξ → ι → MvPolynomial W F) (origin : W → F)
    (T₀ : Finset D) (idx : X ≃ I × ↥T₀) (bad : Finset I)
    (V : Ω → Matrix X X K)
    (agree : ∀ l y, (idx y).1 ∉ bad → ∀ z, σ (Z l y z) = V l y z)
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B : ℝ)
    (τ : F →+* ℂ) (node : W → Fin size) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (π : Equiv.Perm X) (correction : Matrix X X F)
    (lift : Fin (m*s) × Bool → ℤ → Matrix X X F)
    (sample : Fin (m*s) × Bool → ℤ → Matrix X X K)
    (letters : Ξ → Matrix X X (MvPolynomial W F))
    (hletters : letters = fun q => ∑ j ∈ S, weight q j • (Z (f q j)).map C)
    (R₀ L B₂ b₂ α₂ : ℝ) (err : ℕ)
    (hr₂ : 0 < r₂) (hR₀ : 0 < R₀) (hB₂ : 0 ≤ B₂)
    (hg : g.bound ≤ bound) (hM : ∀ j a i l, ‖g.M j a i l‖ ≤ B₂)
    (herr : (err : ℝ) * R₀^3 ≤ Fintype.card X)
    (hL : 0 ≤ L) (hb₂ : 0 ≤ b₂) (hα₂ : 0 ≤ α₂)
    (hw : ∀ l, ∑ j ∈ S, ‖τ (eval (fun i => ((node i).val : F)) (weight l j))‖ ≤ L)
    (split : ∀ t l, boundedLetter m₂ l → ∀ p ∈ S, let j := f (encode t l) p
      ∃ P E : Matrix X X ℂ, (Z j).map τ = g.U₀ j + P + E ∧
        P.rank ≤ err ∧ (∀ a b, ‖g.U₀ j a b‖ ≤ b₂) ∧ ∀ a b, ‖E a b‖ ≤ α₂)
    (hfee : ∀ j, g.cost j ≤ ⌊(Fintype.card X : ℝ) / R₀^3⌋₊)
    (hpadding :
      let A₀ := (↥full → AddChar (faceBox (fun i => N₁*q i)) ℂ) × (↥full → D₁)
      let I₀ := ↥full → Fin (tileRows d₀ (∏ i, q i))
      let Y := JetIndex (fullᶜ).card J × (W₁ × (Fin k₃ → Fin N₁))
      let gap := Fintype.card ((Y × Fin a₁) × Fin r₂) - Fintype.card ((Y × A₀) × I₀)
      let fee := ⌊(Fintype.card X : ℝ) / R₀^3⌋₊
      let charge := k * (3 * 2^k) * (S.card * fee + (S.card * fee + gap))
      Fintype.card A₀ * ((Fintype.card I₀ + r₂ - 1) / r₂) ≤ a₁ ∧
      charge ≤ 2^(U^2) ∧ ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
        (Fintype.card (Fin a₁):ℝ)*Fintype.card (Fin r₂)*Fintype.card Y*((U:ℝ)^500)⁻¹)
    (hB : 1 ≤ B) (hb₁ : (L * b₂) + (L * α₂) ≤ B)
    (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (R δ mass corrBound scaleBound localBound : ℝ) (hd : 0 ≤ δ)
    (hlocal : 0 ≤ localBound)
    (hlocalCost : k * (3 * 2^k) * (bad.card * T₀.card) * n + 2 * rows * Fintype.card X ≤ liftRank * n)
    (hresidual : ∀ t j, j ∈ waveIndices x →
      let z := u t j
      let base := ((digitsOf t z).map letters).prod.map (eval origin)
      let original := ((digitsOf t z).map (fun q => ∑ j ∈ S, σ (eval origin (weight q j)) • V (f q j))).prod
      let residual := base.map σ - original + sample t z * (1 - (waveShear π correction).map σ)
      ((lift t z).map σ).rank ≤ residual.rank ∧
        ∀ i l (ψ : F →+* ℂ), ‖ψ (lift t z i l)‖ ≤ (residual.rank : ℝ) * localBound)
    (hscale : ‖τ scale‖ ≤ scaleBound)
    (hdegree : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ i l,
      (((digitsOf t z).map letters).prod i l).totalDegree ≤ degree)
    (hmass : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ i l,
      let P := ((digitsOf t z).map letters).prod i l
      (∑ e ∈ P.support, ‖τ (P.coeff e)‖) ≤ mass)
    (hcorr : ∀ i l, ‖τ (correction i l)‖ ≤ corrBound)
    (hRop : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * (Fintype.card X * (mass * (max 1 (size : ℝ)) ^ degree) * corrBound + (liftRank : ℝ) * localBound)) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ ≤ R)
    (hRo : scaleBound * (2^M + 2 / (2 : ℝ)^bits) ≤ R)
    (hRi : 2^M + 2 / (2 : ℝ)^bits ≤ R)
    (he : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (Fintype.card X * B)^(k * (3 * 2^k)) * (L * α₂) + 0)) ≤ δ)
    (coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hcore : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card (JetIndex (fullᶜ).card J × (W₁ × (Fin k₃ → Fin N₁))):ℝ) * (L * B₂))^(k * (3 * 2^k))) ≤ coreBound)
    (hrank : ∀ t, ((c t).map τ).rank ≤ r)
    (hn : 0 < n) (hcorrection : (1 - correction).rank * n ≤ 2 * rows * Fintype.card X)
    (hcost : (r + (waveIndices x).card * liftRank) * n + 2 * rows * Fintype.card X ≤ r₁ * n)
    (hwidth : ⌊(Fintype.card (Fin a₁):ℝ)*Fintype.card (Fin r₂)*Fintype.card (JetIndex (fullᶜ).card J × (W₁ × (Fin k₃ → Fin N₁)))*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hbudget : (Fintype.card X : ℝ)^2 * bound * R * bound + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (bound * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * bound) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits)
    (tolerance : ℝ) (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • (waveShear π ((digitsOf t (u t j)).map letters).prod * (waveShear π correction).map C + (lift t (u t j)).map C)) + (c t).map C
    RegisterModel (JetIndex (fullᶜ).card J × (W₁ × (Fin k₃ → Fin N₁))) (Fin r₂) H m N s (Fintype.card (Fin a₁)) digits width entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval (fun i => ((node i).val : F)))).map τ) := by
  subst letters
  have fiber := weighted_coset_fiber (U:=U) (r₁:=r₁) (x:=x) (a:=a₁)
    g Z τ encode f weight S hr₂ hb hB₂ hg hM (fun i => ((node i).val : F))
    err R₀ hR₀ herr hL hb₂ hα₂ hw split hfee hpadding.1 hpadding.2.1 hpadding.2.2
  have hlen (t j) (hj : j ∈ waveIndices x) : (digitsOf t (u t j)).length ≤ k * (3 * 2^k) := by
    obtain ⟨d,heq⟩ := hrep t (u t j) (hu t j hj)
    rw [heq, List.length_map, digitLetters_length]
  have hdiff := mixed_discard_rank σ Z V S f weight origin T₀ idx bad digitsOf u x
    (k * (3 * 2^k)) hlen agree
  let P : Ξ → Matrix X X (MvPolynomial W F) := fun q => ∑ j ∈ S, weight q j • (Z (f q j)).map (C : F →+* MvPolynomial W F)
  let Q := fun q => ∑ j ∈ S, σ (eval origin (weight q j)) • V (f q j)
  exact residual_grid_register_model σ P encode U r₁ x bound
    (L * B₂) (L * b₂) (L * α₂) B τ node scale out input w c digitsOf u π correction lift
    fiber hB (mul_nonneg hL hα₂) hb₁ hk hu hmem hrep height R δ mass corrBound scaleBound localBound hd (mul_nonneg hL hB₂)
    (fun t z => ((digitsOf t z).map P).prod.map (eval origin))
    (fun t z => ((digitsOf t z).map Q).prod) sample hdiff
    hlocal hlocalCost hresidual hscale hdegree hmass hcorr hRop hRo hRi he
    coreBound cap entryBound budget digits width hb hR hc hcore hrank hn hcorrection hcost hwidth
    hbudget hleft hright hcap hentry hdigits tolerance htol
end Q484.General





