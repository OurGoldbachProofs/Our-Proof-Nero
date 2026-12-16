import Q484.QuantFull.BudgetFromGraph
import Q484.QuantFull.Stopped
import Q484.Quant.SectionBudget

namespace Q484.QuantTheta
open Q484.Main Q484.Stopping Q484.Mixed Q484.Tensor Q484.Readout Q484.Quant
open Q484.CompareFull Q484.Upper Q484.Scales Q484.General Q484.PositiveSection Filter
open scoped Classical Matrix

variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t d : ℕ} {E : ℝ} {x₀ : ι → L₀}

private theorem unindex (e : Fin d ≃ Letter ι) {N : ℕ}
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) :
    ∃ A : CoordinateAut (Letter ι) N, g = reindexUnit e A := by
  let M := g.val.submatrix e.symm e.symm
  let V := g.inv.submatrix e.symm e.symm
  have hv : V * M = 1 := by
    unfold V M
    rw [Matrix.submatrix_mul_equiv, g.inv_val, Matrix.submatrix_one_equiv]
  have hm : M * V = 1 := by
    unfold V M
    rw [Matrix.submatrix_mul_equiv, g.val_inv, Matrix.submatrix_one_equiv]
  let A : CoordinateAut (Letter ι) N :=
    { M.mulVecLin with
      invFun := V.mulVec
      left_inv := fun x => by
        change V *ᵥ (M *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hv, Matrix.one_mulVec]
      right_inv := fun x => by
        change M *ᵥ (V *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec] }
  refine ⟨A, Units.ext ?_⟩
  ext i j
  change g.val i j = LinearMap.toMatrix' M.mulVecLin (e i) (e j)
  rw [LinearMap.toMatrix'_apply]
  change _ = (M *ᵥ Pi.single (e j) 1) (e i)
  rw [Matrix.mulVec_single_one]
  change _ = g.val (e.symm (e i)) (e.symm (e j))
  simp

set_option maxHeartbeats 4000000 in
theorem stoppedGraphBudget {seq : QuantitativeInput r t E x₀} (hs : seq.SmallValue)
    (hr : 0 < r) {A C : ℝ} (hA : 1 ≤ A) {b : ℕ} (hb : 1 ≤ b)
    (hc : 0 < C) (hC : ScaleBound b t C)
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} (hu : U.det ≠ 0)
    {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped seq A C τ U v p stage q m) (e : Fin d ≃ Letter ι) :
    let k := Fintype.card ι * r
    ∀ᶠ i in atTop,
      let y := seq.powerStage A i
      let F := powerForms k τ U v C (y (t-1)) y (stage i)
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
      ∀ {Γ : Type} (g : Γ → (Matrix (Fin d) (Fin d) (ZMod (m i ^ k)))ˣ),
        GraphBudget seq τ U v A C (stage i) i (m i) e g := by
  intro k
  obtain ⟨_,recv⟩ := hs.receiver hr hA hb hC (by norm_num : 0 < (1:ℝ)/2)
    (by norm_num) (by norm_num : (0:ℝ) < 1) stop.range
  have hj := stop.range.mono fun _ h => h.1
  have hn : Tendsto (fun i => naturalLevel C (seq.powerStage A i (t-1)) (stage i)) atTop atTop := by
    have ht : 0 < t := by obtain ⟨i,hi⟩ := hj.exists; omega
    have htend := seq.powerStage_tendsto (zero_lt_one.trans_le hA) (show t - 1 < t by omega)
    apply tendsto_atTop.mpr
    intro a
    have hh : ∀ᶠ i in atTop, ∀ j ∈ Finset.range t,
        a ≤ naturalLevel C (seq.powerStage A i (t-1)) j :=
      (eventually_all_finset _).mpr fun j _ =>
        ((naturalLevel_tendsto hc j).comp htend).eventually (eventually_ge_atTop a)
    exact (hh.and hj).mono fun i h => h.1 _ (Finset.mem_range.mpr h.2)
  unfold Stopped at stop
  filter_upwards [stop,recv 1 one_pos,hn.eventually (seq.section_budget hτ U hu v 1)]
    with i hi hH hsec
  intro y F stable
  obtain ⟨_,heq,_,hclose,_,_,cond,_⟩ := hi
  let P := primeWindowSet ⌊y (stage i)⌋₊
  have hcnd := cond
  obtain ⟨_,_,_,hlo,hhi,hpos,hq,hd,_⟩ := hcnd
  have hheight : coeffHeight (seq.f i) ≤ (sampledIndex F P (q i) : ℝ)^1 := by
    rw [pow_one, ← show m i = sampledIndex F P (q i) from heq]
    exact hH.1
  rw [heq]
  intro Γ g
  letI : NeZero (sampledIndex F P (q i) ^ k) := ⟨hpos.ne'⟩
  choose B hB using fun l : ↥P => Submodule.exists_isCompl (reducedEquationLattice l.val F)
  choose M hM using fun γ => unindex e (g γ)
  refine budgetFromGraph seq τ U v A C (stage i) i e cond hq hd B hB M g hM ?_
  intro γ
  exact hsec _ hlo hhi i hheight F stable hclose (fun _ => Sum.inl ()) P hq hd
    (CoordinateAut (Letter ι) (sampledIndex F P (q i) ^ k))
    B hB (orderedTensor _ _ k) (M γ) (fun _ => 0)

#print axioms stoppedGraphBudget
end Q484.QuantTheta

