import Q484.Criterion.GreedyFactors
import Q484.Criterion.SwapFactors
import Q484.Local.WholeRank
import Q484.Local.WholeWave
import Q484.Local.WholeDegree
import Q484.Criterion.FactorDegree

namespace Q484.Criterion
open Q484.Local Q484.Tensor MvPolynomial NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 6000000 in
theorem greedyLiftFactors {F I V D Ξ : Type} [AddCommGroup I] [DecidableEq D] [Fintype D]
    [Nonempty D] [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Ξ] (fw : fullBallApproximation F)
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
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
    (π : Ideal (𝓞 F) → Equiv.Perm (D × I)) (x : ∀ w, V → K w)
    (Z : Ξ → Matrix (D × I) (D × I) F)
    (original : ∀ w, Ξ → Matrix (D × I) (D × I) (K w))
    (M P L : ℝ) (hs : (2 : ℝ)^(-40*P) ≤ M) (hL : 0 ≤ L) (hm : M ≤ (2:ℝ)^L)
    (hR : M * max 1 ((S.card.factorial:ℝ)^c * (2:ℝ)^B) ≤ (2:ℝ)^L)
    (dense : ∀ w, DenseRange (algebraMap F (K w)))
    (hz : ∀ w u i j, ‖algebraMap F (K w) (Z u i j)‖ ≤ M)
    (he : ∀ (w : ↥s) u i j, ‖(original w u -
      ((waveShear (π w.val) (raw u)).map (MvPolynomial.map (algebraMap F (K w)))).map (eval (x w))) i j‖ ≤ (2:ℝ)^(-40*P))
    (ho : ∀ w u i j, ‖original w u i j‖ ≤ M) :
    let σ := fun w => algebraMap F (K w)
    let e := ⌈L / (Real.log p / Real.log 2)⌉₊
    let m := 2*e + ⌈40*P / (Real.log p / Real.log 2)⌉₊ + 1
    let C₀ := (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e)^2
    ∃ corr : Matrix (D × I) (D × I) F, ∃ lift : Ideal (𝓞 F) → Ξ → Matrix (D × I) (D × I) F,
    let out : ↥s → Ξ → Matrix (D × I) (D × I) (MvPolynomial V F) := fun (w : ↥s) u => waveShear (π w.val) (raw u) *
      (waveShear (π w.val) corr).map C + (lift w.val u).map C
    (1 - corr).rank * n ≤ 2 * c * Fintype.card (D × I) ∧
    jointEnvelope (K := F) (fun z => ∃ w u i j d, (out w u i j).coeff d = z)
      ((B + H + Real.log ((S.card.factorial : ℝ)^c) / Real.log 2 + A) * Real.log 2 +
        (2*(e:ℝ)*Real.log p + Real.log (max 1 ((Fintype.card (D × I):ℝ)*C₀))) + Real.log 2) ∧
    (∀ w u i j, (out w u i j).totalDegree ≤ degree) ∧
    (∀ (l : InfinitePlace F) w u i j d, ‖l.embedding ((out w u i j).coeff d)‖ ≤
      ((2:ℝ)^aa l + c * (((S.card:ℝ)+1)^c * ((2:ℝ)^aa l * ((S.card:ℝ)+1)^c + 1))) +
        Fintype.card (D × I) * C₀) ∧
    ∀ (w : ↥s) u, ((lift w.val u).map (σ w)).rank ≤
      ((Z u).map (σ w) - original w u).rank + (1 - corr).rank ∧
      ∀ i j, localPair M ((2:ℝ)^(-40*P)) (σ w (Z u i j))
        (eval (x w) (MvPolynomial.map (σ w) (out w u i j))) := by
  intro σ e m C₀
  let X := ((S.card:ℝ)+1)^c
  let R := max 1 ((S.card.factorial:ℝ)^c * (2:ℝ)^B)
  obtain ⟨U, hr, hu, hf, hi⟩ := greedyFactors fw K prime compatible ultra p S hS n B c hn
    Hrow hh hb (fun u => (raw u).submatrix Prod.swap Prod.swap) b aa hrow
    (fun u i j hij => block u i.swap j.swap hij) good good' hc hc' reg reg' hb'
  obtain ⟨hr',hu',hf',hi'⟩ := swapFactors raw U n B S.card c b aa X X K σ R hr hu hf hi
  let corr := U.submatrix Prod.swap Prod.swap
  let shift := fun v u => waveShear (π v) (raw u)
  let C₁ := fun v (_ : Ξ) => waveShear (π v) corr
  have hprod (v : ↥s) (u : Ξ) (i j : D × I) :
      ‖((((shift v.val u).map (MvPolynomial.map (σ v))).map (eval (x v))) *
        (C₁ v.val u).map (σ v)) i j‖ ≤ (2:ℝ)^L := by
    exact receiving_correction (ultra v) (π v.val) (π v.val) (original v u)
      (((shift v.val u).map (MvPolynomial.map (σ v))).map (eval (x v))) (corr.map (σ v))
      M ((2:ℝ)^(-40*P)) R L (le_trans (by positivity) hs) (by unfold R; positivity)
      (by rw [max_eq_left hs]; exact hR) (hu' v) (ho v u) (he v u) i j
  obtain ⟨lift,J,hJ,hnJ,hlog,hclear,harch,hrank,hpair,henv,hdegree,hbase⟩ :=
    uniformShift s K ultra p L P (ballThreshold F) (fun v => ballWeight p (prime v))
      (fun v => ballWeight_le_one p (prime v)) prime compatible Z shift C₁ degree
      (fun v u i j => hdeg u (π v.val i) (π v.val j)) B S.card c b aa X X A H
      (by unfold X; positivity) ha hcst hb' haa hbudget
      (by intro l v u i j d; unfold shift C₁; rw [waveShear_coeff]; exact hf' l u _ _ d)
      (by intro l v u i j d; unfold shift C₁; rw [waveShear_coeff]; exact hi' l u _ _ d)
      original x M hs hL hm hz he hprod (ballPlaces K p m prime compatible dense ultra fw.finite)
  refine ⟨corr,lift,?_⟩
  intro out
  refine ⟨hr',henv,?_,?_,?_⟩
  · intro v u i j
    exact wholeDegree (shift v.val u) (C₁ v.val u) (lift v.val u)
      (fun i j => hdeg u (π v.val i) (π v.val j)) i j
  · intro l v u i j d
    unfold out
    rw [Matrix.add_apply, MvPolynomial.coeff_add, map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [waveShear_polynomial]
      change ‖l.embedding (((raw u * corr.map C : Matrix (D × I) (D × I) (MvPolynomial V F)).map
        (fun p => p.coeff d)) (π v.val i) (π v.val j))‖ ≤ _
      rw [factorCoeff]
      exact hi' l u _ _ d
    · rw [Matrix.map_apply, coeff_C]
      split
      · exact (harch v u i j l.embedding).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Matrix.rank_le_card_width _)) (by positivity))
      · simp only [map_zero, norm_zero]; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · intro v u
    refine ⟨(hrank v u).trans (whole_error_rank (σ v) (π v.val) (Z u) corr
      (original v u) (((shift v.val u).map (MvPolynomial.map (σ v))).map (eval (x v)))),?_⟩
    intro i j
    change localPair _ _ _ (eval (x v) (((out v u).map (MvPolynomial.map (σ v))) i j))
    rw [show (out v u).map (MvPolynomial.map (σ v)) = _ from hbase v u]
    exact hpair v u i j

end Q484.Criterion





