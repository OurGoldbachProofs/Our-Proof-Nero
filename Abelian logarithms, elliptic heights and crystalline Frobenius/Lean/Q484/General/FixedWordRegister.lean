import Q484.General.ConstantWord
import Q484.General.RankWordRegister
import Q484.General.DiscardRank
import Q484.General.EmbeddingRank
import Q484.General.LiftBudget
namespace Q484.General
open Q484.Local
open Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Matrix MvPolynomial
variable {F X Core A Rep W : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem fixed_word_register_model {Ξ K : Type} [Field K] (σ : F →+* K)
    {n rows r discarded liftRank bits U₀ M T : ℕ} {k m₂ : ℕ}
    (Z removed : Ξ → Matrix X X F)
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (τ : F →+* ℂ) (a : W → F) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (π : Equiv.Perm X) (correction : Matrix X X F)
    (lift : Fin (m*s) × Bool → ℤ → Matrix X X F)
    (fiber : OrbitFiber (m₂ := m₂) (fun l => ((Z l).map C).map (eval a)) τ encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B)
    (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (R δ opBound scaleBound localBound : ℝ) (hd : 0 ≤ δ) (hB₁ : 0 ≤ B₁)
    (hscale : ‖τ scale‖ ≤ scaleBound)
    (hlocal : 0 ≤ localBound)
    (hlocalCost : k * (3 * 2^k) * discarded * n + 2 * rows * Fintype.card X ≤ liftRank * n)
    (hdiscard : ∀ w : List Ξ, ((w.map Z).prod - (w.map removed).prod).rank ≤ w.length * discarded)
    (hresidual : ∀ t j, j ∈ waveIndices x →
      let z := u t j
      let base := ((digitsOf t z).map Z).prod
      let original := ((digitsOf t z).map removed).prod.map σ
      let sample := (waveShear π base).map σ
      let residual := base.map σ - original + sample * (1 - (waveShear π correction).map σ)
      ((lift t z).map σ).rank ≤ residual.rank ∧
        ∀ i l (ψ : F →+* ℂ), ‖ψ (lift t z i l)‖ ≤ (residual.rank : ℝ) * localBound)
    (hop : ∀ t j, j ∈ waveIndices x → ∀ i l,
      ‖τ ((((digitsOf t (u t j)).map Z).prod * correction) i l)‖ ≤ opBound)
    (hRop : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * (opBound + (liftRank : ℝ) * localBound)) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ ≤ R)
    (hRo : scaleBound * (2^M + 2 / (2 : ℝ)^bits) ≤ R)
    (hRi : 2^M + 2 / (2 : ℝ)^bits ≤ R)
    (he : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (Fintype.card X * B)^(k * (3 * 2^k)) * α + 0)) ≤ δ)
    (coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hcore : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card Core:ℝ) * B₁)^(k * (3 * 2^k))) ≤ coreBound)
    (hrank : ∀ t, ((c t).map τ).rank ≤ r)
    (hn : 0 < n) (hcorrection : (1 - correction).rank * n ≤ 2 * rows * Fintype.card X)
    (hcost : (r + (waveIndices x).card * liftRank) * n + 2 * rows * Fintype.card X ≤ r₁ * n)
    (hwidth : ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hbudget : (Fintype.card X : ℝ)^2 * bound * R * bound + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (bound * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * bound) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits)
    (tolerance : ℝ) (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • (waveShear π (((digitsOf t (u t j)).map Z).prod.map C) * (waveShear π correction).map C + (lift t (u t j)).map C)) + (c t).map C
    RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval a)).map τ) := by
  have hlen (t j) (hj : j ∈ waveIndices x) : (digitsOf t (u t j)).length ≤ k * (3 * 2^k) := by
    obtain ⟨d,heq⟩ := hrep t (u t j) (hu t j hj)
    rw [heq, List.length_map, digitLetters_length]
  have hdiff := discard_word_rank σ Z removed digitsOf u x (k * (3 * 2^k)) discarded
    (k * (3 * 2^k) * discarded) hdiscard hlen le_rfl
  have h (t j) (hj : j ∈ waveIndices x) := lift_budget σ π ((digitsOf t (u t j)).map Z).prod
    correction (lift t (u t j)) (((digitsOf t (u t j)).map removed).prod.map σ)
    ((waveShear π ((digitsOf t (u t j)).map Z).prod).map σ) hn (hdiff t j hj)
    hcorrection hlocalCost hlocal (hresidual t j hj).1 (hresidual t j hj).2
  have result := rank_word_register_model (liftRank := liftRank) (fun j => (Z j).map C) encode
    U r₁ x bound B₁ b₁ α B τ a scale out input w c digitsOf u π correction lift fiber hB hα hb₁
    hk hu hmem hrep height R δ (opBound + (liftRank : ℝ) * localBound) scaleBound hd hB₁
    (fun t j hj => (embedding_rank_le σ τ _).trans (h t j hj).1) hscale
    (fun t j hj => constant_corrected_bound τ a Z (digitsOf t (u t j)) π correction (lift t (u t j))
      (hop t j hj) (fun i l => (h t j hj).2 i l τ))
    hRop hRo hRi he coreBound cap entryBound budget digits width hb hR hc hcore hrank hn hcorrection
    hcost hwidth hbudget hleft hright hcap hentry hdigits tolerance htol
  simpa only [constant_word] using result
end Q484.General
