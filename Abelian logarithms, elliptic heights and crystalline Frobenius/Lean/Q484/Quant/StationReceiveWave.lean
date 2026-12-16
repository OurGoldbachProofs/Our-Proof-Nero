import Q484.Mixed.ReceiveLetters
import Q484.Mixed.ReceiveDenominator
import Q484.Local.GreedyWave
import Q484.Local.FullBall

namespace Q484.Quant
open Q484.Mixed Q484.Division Q484.Local Q484.Tensor Q484.Smooth
open NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8500000 in
theorem station_receive_wave {F I V Drow : Type} [AddCommGroup I] [Nonempty I] [Fintype Drow] [DecidableEq Drow] [Nonempty Drow] {m₀ s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (y : ℝ)
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) F)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (hden₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, IdealClears J (Z t u i j))
    (d : ℕ)
    (localHeight prec : ℝ) (hprec : 0 ≤ prec)
    {C : Type} [NormedField C] [CompleteSpace C] [Algebra Base C]
    (σ : ↥(primesOverFinset place (𝓞 F)) → F →ₐ[Base] C)
    (hnorm : ‖(p : C)‖ = (p : ℝ)⁻¹)
    (hcompat : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → (vPrime (NeZero.ne place) v).valuation F a ≤ 1)
    (xp : ∀ v, V → closureField (σ v))
    (values : ∀ v, waveDomain m₀ s₀ y → Matrix (I × Drow) (I × Drow) (closureField (σ v)))
    (packets : waveDomain m₀ s₀ y → Matrix (I × Drow) (I × Drow) (MvPolynomial V F))
    (permAt : ↥(primesOverFinset place (𝓞 F)) → Equiv.Perm (I × Drow))
    (hblock : ∀ u i j, i.1 ≠ j.1 → packets u i j = 0)
    (selected : Finset I) (hsel : selected.Nonempty) (n rawBits rows : ℕ) (hlen : n ^ 2 ≤ selected.card)
    (fw : complexBallApproximation F)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + selected.card * Hrow ≤ rawBits * Real.log 2)
    (finBound : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (letterRaw packets u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) Hrow)

    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (hc : ∀ l x, (selected.filter fun y => ¬ good l (x+y)).card ≤ rows)
    (hc' : ∀ l x, (selected.filter fun y => ¬ good' l (x+y)).card ≤ rows)
    (reg : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, good l i → ∀ k r,
      l ((letterRaw packets u.1.1 u.1.2 (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ finBound l)
    (reg' : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, good' l i → ∀ k r,
      ‖l.embedding ((letterRaw packets u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)

    (boundExp Hbudget : ℝ) (hA : 0 ≤ boundExp)
    (hcst : 1 + rows * (((selected.card : ℝ) + 1)^rows * (((selected.card : ℝ) + 1)^rows + 1)) ≤ (2 : ℝ) ^ boundExp)
    (hb' : ∀ w, 0 ≤ finBound w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r finBound aa ≤ Hbudget)
    (m : ℝ) (hm : 0 ≤ m)
    (hR : (2 : ℝ)^m * max 1 ((selected.card.factorial : ℝ)^rows * (2 : ℝ)^rawBits) ≤ (2 : ℝ)^localHeight)
    (hpad : (J.absNorm : ℝ) ≤ (2:ℝ)^m)
    (hwave : ∀ v u i j, (packets u i j).totalDegree ≤ d ∧
      ‖(values v u - ((waveShear (permAt v) (packets u)).map
        (MvPolynomial.map (closureFieldMap (σ v)).toRingHom)).map (eval (xp v))) i j‖ ≤
        (2:ℝ)^(-40 * prec) ∧ ‖values v u i j‖ ≤ (2:ℝ)^m) :
    let places := primesOverFinset place (𝓞 F)
    let K := receiveField F p place
    let permutation := letterPermutation places permAt
    let raw := letterRaw packets
    ∃ e : ∀ v, K v ≃+* closureField (σ v), ∃ x : ∀ v, V → K v,
    ∃ original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × Drow) (I × Drow) (K v),
      (∀ v, Isometry (e v) ∧
        (∀ a : F, e v (algebraMap F (K v) a) = closureFieldMap (σ v) a) ∧
        e v ∘ x v = xp v ∧ ∀ u, (original v u).map (e v) = values v u) ∧
      gridWaveConclusion y places K p localHeight prec Z permutation selected.card
        rawBits rows d boundExp Hbudget original x m
        (fun U => (1 - U).rank * n ≤ 2 * rows * Fintype.card (I × Drow)) raw ∧
      (∀ v (u : waveDomain m₀ s₀ y) i j,
        ‖algebraMap F (K v) (Z u.1.1 u.1.2 i j)‖ ≤ (2 : ℝ)^m) ∧
      (∀ v : ↥places, ∀ (u : waveDomain m₀ s₀ y) i j,
        ‖(original v u - ((waveShear (permutation v.val) (raw u.1.1 u.1.2)).map
          (MvPolynomial.map (algebraMap F (K v)))).map (eval (x v))) i j‖ ≤
          (2 : ℝ)^(-40 * prec)) ∧
      ∀ v u i j, ‖original v u i j‖ ≤ (2 : ℝ)^m := by
  intro places K permutation raw
  have hz0 := receive_hz0_absNorm p place Z hden₀ hJ hpad
  obtain ⟨e,x,original,he,block,hdeg,ht0,ho0⟩ := receive_letters p place σ hnorm hcompat xp
    values packets permAt (m := m) (prec := prec) hblock hwave
  refine ⟨e,x,original,he,?_,hz0,ht0,ho0⟩
  have hsizeLocal : (2 : ℝ)^m ≤ (2 : ℝ)^localHeight :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ (2 : ℝ)^m) (le_max_left _ _)).trans hR
  have hH : 0 ≤ localHeight := by
    by_contra! hneg
    exact (not_lt_of_ge hsizeLocal)
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (hneg.trans_le hm))
  have herror : (2 : ℝ)^(-40 * prec) ≤ (2 : ℝ)^m :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hm,hprec])
  exact greedyWave y places K (receive_ultra F p place) p localHeight prec
    (receive_dense F p place) fw.real (vPrime (F := F) (NeZero.ne place))
    (receive_compatible F p place) Z permutation selected hsel n rawBits rows hlen
    Hrow hh hb raw finBound aa hrow block good good' hc hc' reg reg' d hdeg
    boundExp Hbudget hA hcst hb' haa hbudget original x m herror hH hsizeLocal hR

end Q484.Quant
