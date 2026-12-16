import Q484.Criterion.ZeroGridFactors
import Q484.Local.DiscMatrixTransfer
import Q484.PositiveSection.ZeroShiftedCut

namespace Q484.Criterion
open Q484.Readout Q484.Local Q484.Tensor Q484.Arch Q484.PositiveSection MvPolynomial NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 6000000 in
theorem zeroDiscFactors {F I V D Ξ : Type} [AddCommGroup I] [DecidableEq D] [Fintype D]
    [Nonempty D] [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Ξ] (fw : fullBallApproximation F)
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ w (x : F), ‖algebraMap F (K w) x‖ ≤ 1 → (prime w).valuation F x ≤ 1)
    (ultra : ∀ w (x y : K w), ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [Fact p.Prime] [∀ w, NormedAlgebra ℚ_[p] (K w)]
    (S : Finset I) (hS : S.Nonempty) (n B c : ℕ) (hn : n ^ 2 ≤ S.card)
    {l : ℕ} (J : ℕ) (idx : D × I ≃ I × ↥(Q484.Smooth.jetIndices l J))
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (jet : Ξ → I → (Fin l → ℕ) → MvPolynomial V F)
    (Hrow H Hrecv : ℝ) (recv : Finset (FinitePlace F))
    (g r : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (good : FinitePlace F → I → Prop) (arch : InfinitePlace F → I → Prop)
    (degree : ℕ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u j m, (jet u i j).coeff m = z) Hrow)
    (hg : ∀ v, 0 ≤ g v) (hr : ∀ v, 0 ≤ r v) (ha₀ : ∀ w, 0 ≤ a w)
    (hc : ∀ s, coefficientCost s g a ≤ H)
    (hc' : ∀ s, coefficientCost s r (fun _ => 0) ≤ Hrecv)
    (hf : ∀ v ∉ recv, ∀ i, good v i → ∀ z, (∃ u j m, (jet u i j).coeff m = z) → v z ≤ Real.exp (g v))
    (hrec : ∀ v ∈ recv, ∀ i, good v i → ∀ u, ∀ j ∈ Q484.Smooth.jetIndices l J, ∀ m, v ((jet u i j).coeff m) ≤ Real.exp (r v))
    (ha : ∀ w i, arch w i → ∀ z, (∃ u j m, (jet u i j).coeff m = z) →
      ‖w.embedding z‖ ≤ Real.exp (a w))
    (hd : ∀ u i j, (jet u i j).totalDegree ≤ degree) 
    (hh : 0 ≤ Hrow) (hb : ballThreshold F + S.card * Hrow ≤ B * Real.log 2)
    (hcount : ∀ l x, (S.filter fun y => ¬ good l (x+y)).card ≤ c)
    (harch : ∀ l x, (S.filter fun y => ¬ arch l (x+y)).card ≤ c)
    (A : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((S.card:ℝ)+1)^c * (((S.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^A)
    (Φ : Ideal (𝓞 F) → Equiv.Perm I) (x : ∀ w, V → K w)
    (Z : Ξ → Matrix (D × I) (D × I) F)
    (val : ∀ w, Ξ → I → (Fin l → ℕ) → K w)
    (keep : ↥s → I → Prop) [∀ w, DecidablePred (keep w)]
    (M P L : ℝ) (hs : (2 : ℝ)^(-40*P) ≤ M) (hL : 0 ≤ L) (hm : M ≤ (2:ℝ)^L)
    (hR : M * max 1 ((S.card.factorial:ℝ)^c * (2:ℝ)^B) ≤ (2:ℝ)^L)
    (dense : ∀ w, DenseRange (algebraMap F (K w)))
    (hz : ∀ w u i j, ‖algebraMap F (K w) (Z u i j)‖ ≤ M)
    (hoff : ∀ w u y, ¬ keep w y → ∀ j, (∑ t, j t) ≤ J → jet u y j = 0)
    (hclose : ∀ (w : ↥s) u y, keep w (Φ w.val y) → ∀ j, (∑ t, j t) ≤ J →
      ‖eval (x w) (MvPolynomial.map (algebraMap F (K w)) (jet u (Φ w.val y) j)) - val w u y j‖ ≤ (2:ℝ)^(-40*P))
    (hsize : ∀ (w : ↥s) u y, keep w (Φ w.val y) → ∀ j, (∑ t, j t) ≤ J → ‖val w u y j‖ ≤ M) :
    let raw := fun u => shiftedJet (Q484.Smooth.jetIndices l J) idx 1 (jet u)
    let aa := fun w => a w / Real.log 2
    let π := fun v => shiftPerm (Q484.Smooth.jetIndices l J) idx (Φ v)
    let original := fun (w : ↥s) u => shiftedJet (Q484.Smooth.jetIndices l J) idx
      ((Φ w.val).trans ((1 : Equiv.Perm I).trans (Φ w.val).symm))
      (fun y j => if keep w (Φ w.val y) then val w u y j else 0)
    let σ := fun w => algebraMap F (K w)
    let e := ⌈L / (Real.log p / Real.log 2)⌉₊
    let m := 2*e + ⌈40*P / (Real.log p / Real.log 2)⌉₊ + 1
    let C₀ := (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e)^2
    ∃ corr : Matrix (D × I) (D × I) F, ∃ lift : Ideal (𝓞 F) → Ξ → Matrix (D × I) (D × I) F,
    let out : ↥s → Ξ → Matrix (D × I) (D × I) (MvPolynomial V F) := fun (w : ↥s) u => waveShear (π w.val) (raw u) *
      (waveShear (π w.val) corr).map C + (lift w.val u).map C
    (1 - corr).rank * n ≤ 2 * c * Fintype.card (D × I) ∧
    jointEnvelope (K := F) (fun z => ∃ w u i j d, (out w u i j).coeff d = z)
      ((B + (H + Hrecv) / Real.log 2 + Real.log ((S.card.factorial : ℝ)^c) / Real.log 2 + A) * Real.log 2 +
        (2*(e:ℝ)*Real.log p + Real.log (max 1 ((Fintype.card (D × I):ℝ)*C₀))) + Real.log 2) ∧
    (∀ w u i j, (out w u i j).totalDegree ≤ degree) ∧
    (∀ (l : InfinitePlace F) w u i j d, ‖l.embedding ((out w u i j).coeff d)‖ ≤
      ((2:ℝ)^aa l + c * (((S.card:ℝ)+1)^c * ((2:ℝ)^aa l * ((S.card:ℝ)+1)^c + 1))) +
        Fintype.card (D × I) * C₀) ∧
    ∀ (w : ↥s) u, ((lift w.val u).map (σ w)).rank ≤
      ((Z u).map (σ w) - original w u).rank + (1 - corr).rank ∧
      ∀ i j, localPair M ((2:ℝ)^(-40*P)) (σ w (Z u i j))
        (eval (x w) (MvPolynomial.map (σ w) (out w u i j))) := by
  intro raw aa π original
  have pair (w : ↥s) (u : Ξ) := discMatrixTransferZero (J := J) (Q484.Smooth.jetIndices l J)
    (fun j hj => ((Q484.Smooth.mem_jetIndices _ _ _).mp hj).le)
    idx (Φ w.val) 1 (algebraMap F (K w)) (x w) (jet u) (val w u) (keep w)
    (by positivity : 0 ≤ (2:ℝ)^(-40*P)) (le_trans (by positivity) hs)
    (hoff w u) (hclose w u) (hsize w u)
  exact zeroGridFactors fw s K prime compatible ultra p S hS n B c hn J idx hidx jet Hrow H Hrecv
    recv g r a good arch degree hrow hg hr ha₀ hc hc' hf hrec ha hd hh hb hcount harch A hA
    hcst π x Z original M P L hs hL hm hR dense hz (fun w u => (pair w u).1)
    (fun w u => (pair w u).2)

end Q484.Criterion

