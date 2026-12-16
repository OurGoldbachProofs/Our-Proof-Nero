import Q484.QuantFull.LayerClose
import Q484.QuantFull.GridCorrected
import Q484.Quant.WindowProduct
import Q484.Upper.Actual

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter
open scoped Classical Matrix
open Q484.CompareFull Q484.Upper
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 4000000 in
theorem QuantitativeInput.SmallValue.integerLayer {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : Fin d ≃ Letter ι) (R : Type) [Field R] [CharZero R] [Algebra R ℂ]
    {A C : ℝ} {b : ℕ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    (hb : 1 ≤ b) (hC : ScaleBound b u C)
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} (hu : U.det ≠ 0)
    {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped x A C τ U v p stage q m) (j : ℕ) (hj : j < u) :
    let k := Fintype.card ι * r
    let a := exponent d k
    ∀ {β L : ℝ}, 0 < β → β < 1 → 0 < L →
    (∀ w : ℕ, w ≤ u-j → a*((1+x.θ)*(k:ℝ))*w < L) →
    Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (stageD β L (x.powerStage A n j)))
      atTop (nhds 0) →
    ∃ η : ℝ, 0 < η ∧
    ∀ (B : ℕ) (t : ℝ), ∀ᶠ n in atTop, stage n = j →
      let y := x.powerStage A n
      let D := stageD β L (y j)
      let F := powerForms k τ U v C (y (u-1)) y j
      let P := (m n:ℝ)*(⌈D⌉₊:ℝ)^((1+x.θ)*a)
      let W := equationSpace ℚ F
      let V := W ⊓ LinearMap.ker (integralForm ℚ (x.c n))
      ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N)),
        let group := S.map (permute (wordEquiv k e) N).toAddMonoidHom
        let near := Q484.QuantTheta.Close x.θ group (⌈D⌉₊:ℝ) η ((2:ℝ)^(-(P*smoothR (m n)^t)))
        (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
        FrequencyBudget S ((rationalLattice V).toAddSubgroup.map (reduceIntegral N))
          (∏ l ∈ primeWindowSet ⌊y j⌋₊, l) →
        ∀ w : ι → ℤ, (∀ i, (w i).natAbs ≤ (m n)^B) →
          let M := periodDiagonal τ U * jetMatrix (fun i => (w i : ℂ))
          near (sampleDirection (gridJets R x n e) w (fun _ => (M.submatrix e e)ᵀ)) := by
  intro k a β L hβ hβ' hL hgap hrow
  obtain ⟨η,hη,h⟩ := hs.layerCloseFixed hr hd (wordEquiv k e) hA hsize hb hC hτ hu stop j hj
    hβ hβ' hL hgap hrow
  refine ⟨η,hη,?_⟩
  intro B t
  filter_upwards [h B t,(x.powerStage_tendsto (zero_lt_one.trans_le hA) hj).eventually window_product]
    with n hn hp
  intro hjn y D F P W V N S group near stable hi w hw M
  rw [gridCorrected]
  apply (hn hjn S).2 stable
  · exact (Real.exp_le_exp.mpr hp.2.1).trans ((Real.exp_log hp.1).le.trans (Nat.cast_le.mpr hi.1))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hw i

#print axioms QuantitativeInput.SmallValue.integerLayer
end Q484.Quant

