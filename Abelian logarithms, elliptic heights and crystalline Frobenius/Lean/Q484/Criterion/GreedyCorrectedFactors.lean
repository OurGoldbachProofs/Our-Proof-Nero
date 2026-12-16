import Q484.Criterion.GreedyFactors
import Q484.Criterion.SwapFactors
import Q484.Criterion.CorrectedFactors

namespace Q484.Criterion
open Q484.Local Q484.Tensor MvPolynomial NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 3200000 in
theorem greedyCorrectedFactors {F I V D Ξ W : Type} [AddCommGroup I] [DecidableEq D] [Fintype D]
    [Nonempty D] [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Ξ] (fw : fullBallApproximation F)
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ w (x : F), ‖algebraMap F (K w) x‖ ≤ 1 → (prime w).valuation F x ≤ 1)
    (ultra : ∀ w (x y : K w), ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [Fact p.Prime] [∀ w, NormedAlgebra ℚ_[p] (K w)]
    (S : Finset I) (hS : S.Nonempty) (n B c : ℕ) (hn : n ^ 2 ≤ S.card)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + S.card * Hrow ≤ B * Real.log 2)
    (raw : Ξ → Matrix (D × I) (D × I) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k r d,
      (raw u (k,i) (r,i)).coeff d = z) Hrow)
    (block : ∀ u (i j : D × I), i.2 ≠ j.2 → raw u i j = 0)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (hc : ∀ l x, (S.filter fun y => ¬ good l (x+y)).card ≤ c)
    (hc' : ∀ l x, (S.filter fun y => ¬ good' l (x+y)).card ≤ c)
    (reg : ∀ (l : FinitePlace F) u d i, good l i → ∀ k r,
      l ((raw u (k,i) (r,i)).coeff d) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u d i, good' l i → ∀ k r,
      ‖l.embedding ((raw u (k,i) (r,i)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
    (hb' : ∀ w, 0 ≤ b w) 
    (A H : ℝ) (ha : 0 ≤ A)
    (hcst : 1 + c * (((S.card:ℝ)+1)^c * (((S.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^A)
    (haa : ∀ w, 0 ≤ aa w) (hbudget : ∀ s, coefficientCost s b aa ≤ H)
    (degree : ℕ) (hdeg : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (π : W → Equiv.Perm (D × I)) (x : ∀ w, V → K w)
    (Z : Ξ → Matrix (D × I) (D × I) F)
    (original : ∀ w, Ξ → Matrix (D × I) (D × I) (K w))
    (δ M : ℝ)
    (he : ∀ w u i j, ‖(original w u -
      ((waveShear (π w) (raw u)).map (MvPolynomial.map (algebraMap F (K w)))).map (eval (x w))) i j‖ ≤ δ)
    (ho : ∀ w u i j, ‖original w u i j‖ ≤ M) :
    ∃ corr : Matrix (D × I) (D × I) F,
    (1 - corr).rank * n ≤ 2 * c * Fintype.card (D × I) ∧
    let σ := fun w => algebraMap F (K w)
    let P := fun u => raw u * corr.map (C : F →+* MvPolynomial V F)
    let U := fun w u => original w u * (waveShear (π w) corr).map (σ w)
    let R := max 1 ((S.card.factorial:ℝ)^c * (2:ℝ)^B)
    jointEnvelope (K := F) (fun z => ∃ u i j d, (P u i j).coeff d = z)
      ((B + H + Real.log ((S.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) ∧
    (∀ u i j, (P u i j).totalDegree ≤ degree) ∧
    (∀ (l : InfinitePlace F) u i j d, ‖l.embedding ((P u i j).coeff d)‖ ≤
      (2 : ℝ) ^ aa l + c * (((S.card:ℝ)+1)^c * ((2 : ℝ) ^ aa l * ((S.card:ℝ)+1)^c + 1))) ∧
    ∀ w u, ((Z u).map (σ w) - U w u).rank ≤
      ((Z u).map (σ w) - original w u).rank + (1 - corr).rank ∧
      (∀ i j, ‖(U w u - ((waveShear (π w) (P u)).map
        (MvPolynomial.map (σ w))).map (eval (x w))) i j‖ ≤ δ * R) ∧
      ∀ i j, ‖U w u i j‖ ≤ M * R := by
  let σ := fun w => algebraMap F (K w)
  let X := ((S.card:ℝ)+1)^c
  let R := max 1 ((S.card.factorial:ℝ)^c * (2:ℝ)^B)
  obtain ⟨U, hr, hu, hf, hi⟩ := greedyFactors fw K prime compatible ultra p S hS n B c hn
    Hrow hh hb (fun u => (raw u).submatrix Prod.swap Prod.swap) b aa hrow
    (fun u i j hij => block u i.swap j.swap hij) good good' hc hc' reg reg' hb'
  obtain ⟨hr',hu',hf',hi'⟩ := swapFactors raw U n B S.card c b aa X X K σ R hr hu hf hi
  refine ⟨U.submatrix Prod.swap Prod.swap,hr',?_⟩
  have h := correctedFactors raw (U.submatrix Prod.swap Prod.swap) B S.card c b aa X X A H
    (by unfold X; positivity) ha hcst hb' haa hbudget hf' hi' degree hdeg K σ ultra π x Z original δ M R he ho hu'
  have hR : max 1 R = R := max_eq_right (le_max_left _ _)
  simp only [hR] at h
  exact h

end Q484.Criterion
