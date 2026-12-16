import Q484.General.RankGridRegister
import Q484.General.LiftBudget
namespace Q484.General
open Q484.Local
open Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Matrix MvPolynomial
variable {F X Core A Rep W : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem residual_grid_register_model {Ξ K : Type} [Field K] (σ : F →+* K)
    {n rows r unused liftRank bits U₀ M T : ℕ} {k m₂ size degree : ℕ}
    (letters : Ξ → Matrix X X (MvPolynomial W F))
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (τ : F →+* ℂ) (node : W → Fin size) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (π : Equiv.Perm X) (correction : Matrix X X F)
    (lift : Fin (m*s) × Bool → ℤ → Matrix X X F)
    (fiber : OrbitFiber (m₂ := m₂) (fun l => (letters l).map (eval (fun i => ((node i).val : F)))) τ encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B)
    (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (R δ mass corrBound scaleBound localBound : ℝ) (hd : 0 ≤ δ) (hB₁ : 0 ≤ B₁)
    (base : Fin (m*s) × Bool → ℤ → Matrix X X F)
    (original sample : Fin (m*s) × Bool → ℤ → Matrix X X K)
    (hunused : ∀ t j, j ∈ waveIndices x →
      ((base t (u t j)).map σ - original t (u t j)).rank ≤ unused)
    (hlocal : 0 ≤ localBound)
    (hlocalCost : unused * n + 2 * rows * Fintype.card X ≤ liftRank * n)
    (hresidual : ∀ t j, j ∈ waveIndices x →
      let z := u t j
      let residual := (base t z).map σ - original t z + sample t z * (1 - (waveShear π correction).map σ)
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
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • (waveShear π ((digitsOf t (u t j)).map letters).prod * (waveShear π correction).map C + (lift t (u t j)).map C)) + (c t).map C
    RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval (fun i => ((node i).val : F)))).map τ) := by
  have h (t j) (hj : j ∈ waveIndices x) := lift_budget σ π (base t (u t j)) correction
    (lift t (u t j)) (original t (u t j)) (sample t (u t j)) hn (hunused t j hj)
    hcorrection hlocalCost hlocal (hresidual t j hj).1 (hresidual t j hj).2
  exact rank_grid_register_model σ letters encode U r₁ x bound B₁ b₁ α B τ node scale out input
    w c digitsOf u π correction lift fiber hB hα hb₁ hk hu hmem hrep height R δ mass corrBound
    scaleBound ((liftRank : ℝ) * localBound) hd hB₁ (fun t j hj => (h t j hj).1)
    (fun t j hj i l => (h t j hj).2 i l τ) hscale hdegree hmass hcorr hRop hRo hRi he
    coreBound cap entryBound budget digits width hb hR hc hcore hrank hn hcorrection hcost hwidth
    hbudget hleft hright hcap hentry hdigits tolerance htol
end Q484.General
