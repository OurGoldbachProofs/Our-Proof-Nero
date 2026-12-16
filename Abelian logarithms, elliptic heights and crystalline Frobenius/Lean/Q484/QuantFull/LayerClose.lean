import Q484.QuantFull.TwoSamples
import Q484.QuantFull.LayerBudget
import Q484.QuantFull.PermuteDist
import Q484.QuantFull.Stopped
import Q484.QuantFull.ThetaFour
import Q484.QuantFull.Corrected
import Q484.QuantFull.DistanceBoth

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 4000000 in
theorem QuantitativeInput.SmallValue.layerCloseFixed {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : (Fin (Fintype.card ι * r) → Fin d) ≃ (Fin (Fintype.card ι * r) → Letter ι))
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
        let idx := fun T => ((S ⊔ (rationalLattice T).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
        let group := S.map (permute e N).toAddMonoidHom
        let near := Close x.θ group (⌈D⌉₊:ℝ) η ((2:ℝ)^(-(P*smoothR (m n)^t)))
        (D^L ≤ idx W → near (sample k τ U v ∘ e)) ∧
        ((∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
          Real.exp ((Real.log 2/40)*y j) ≤ idx V →
          ∀ w : ι → ℂ, ‖w‖ ≤ (m n:ℝ)^B → near (x.corrected n τ U w ∘ e)) := by
  intro k a β L hβ hβ' hL hgap hrow
  obtain ⟨η,hη,bud⟩ := x.layer_budgetsFixed hr hd e hA hsize j hj hβ hβ' hL hgap hrow
  refine ⟨η,hη,?_⟩
  intro B t
  obtain ⟨hp,receive⟩ := hs.receiver hr hA hb hC hβ hβ' hL stop.range
  let lev := fun n => naturalLevel C (x.powerStage A n (u-1)) (stage n)
  have ht : Tendsto lev atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    filter_upwards [stop,hp.m_top.eventually (eventually_ge_atTop (2*l))] with n h hm
    have hhi : m n ≤ 2 * lev n := h.2.1.le.trans h.2.2.2.2.2.2.1.2.2.2.2.1
    omega
  have hk : 0 < k := Nat.mul_pos Fintype.card_pos hr
  filter_upwards [stop,bud,receive 1 zero_lt_one,ht.eventually (eventually_ge_atTop 32),
    ht.eventually (x.corrected_near hτ U hu v B), ht.eventually (two_samples hτ hu v hk),
    distanceBoth hp d k x.ht' (Real.sqrt (Fintype.card (Fin k → Fin d):ℝ)) t]
    with n h budn recn hn corr two dist
  intro hjn y D F P W V N S idx group near
  unfold lev at hn corr two
  rw [hjn] at h hn corr two dist
  obtain ⟨_,hme,hrank,hclose,hrows,hpos,hcond,_⟩ := h
  have hl := hcond.2.2.2.1.trans hme.ge
  have hm := hme.le.trans hcond.2.2.2.2.1
  obtain ⟨hW,hV⟩ := budn F hrows hpos hrank S
  constructor
  · intro hi
    refine ⟨pull e W,hW hi,(permuteDist e F ?_).trans dist.2⟩
    apply hclose.trans
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by have := level_exponents (d := 0) hn hm (Nat.zero_le _); omega)
  · intro stable hi w hw
    have hne := cut_ne_bot F (x.c n) (two _ stable hclose)
    have hc := corr (m n) hl hm n recn.1 _ stable hclose w hw
    exact ⟨pull e V,hV hne hi,(permuteCutDist e F (x.c n) hc).trans dist.2⟩

set_option maxHeartbeats 4000000 in
theorem QuantitativeInput.SmallValue.layerClose {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : (Fin (Fintype.card ι * r) → Fin d) ≃ (Fin (Fintype.card ι * r) → Letter ι))
    {A C : ℝ} {b : ℕ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    (hb : 1 ≤ b) (hC : ScaleBound b u C)
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} (hu : U.det ≠ 0)
    {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped x A C τ U v p stage q m) (j : ℕ) (hj : j < u) :
    let k := Fintype.card ι * r
    let a := exponent d k
    ∃ β L η : ℝ, 0 < β ∧ β < 1 ∧ 0 < L ∧ L*β < a ∧ 0 < η ∧
    ∀ (B : ℕ) (t : ℝ), ∀ᶠ n in atTop, stage n = j →
      let y := x.powerStage A n
      let D := stageD β L (y j)
      let F := powerForms k τ U v C (y (u-1)) y j
      let P := (m n:ℝ)*(⌈D⌉₊:ℝ)^((1+x.θ)*a)
      let W := equationSpace ℚ F
      let V := W ⊓ LinearMap.ker (integralForm ℚ (x.c n))
      ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N)),
        let idx := fun T => ((S ⊔ (rationalLattice T).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
        let group := S.map (permute e N).toAddMonoidHom
        let near := Close x.θ group (⌈D⌉₊:ℝ) η ((2:ℝ)^(-(P*smoothR (m n)^t)))
        (D^L ≤ idx W → near (sample k τ U v ∘ e)) ∧
        ((∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
          Real.exp ((Real.log 2/40)*y j) ≤ idx V →
          ∀ w : ι → ℂ, ‖w‖ ≤ (m n:ℝ)^B → near (x.corrected n τ U w ∘ e)) := by
  intro k a
  have hk : 0 < k := Nat.mul_pos Fintype.card_pos hr
  have ha : 0 < a := by unfold a exponent; positivity
  obtain ⟨β,L,hβ,hβ',hL,hLβ,hgap,_,hrow,_⟩ := x.layer_parameters hr ha hA j hj
  obtain ⟨η,hη,h⟩ := hs.layerCloseFixed hr hd e hA hsize hb hC hτ hu stop j hj hβ hβ' hL hgap hrow
  exact ⟨β,L,η,hβ,hβ',hL,hLβ,hη,h⟩

#print axioms QuantitativeInput.SmallValue.layerCloseFixed
#print axioms QuantitativeInput.SmallValue.layerClose
end Q484.Quant




