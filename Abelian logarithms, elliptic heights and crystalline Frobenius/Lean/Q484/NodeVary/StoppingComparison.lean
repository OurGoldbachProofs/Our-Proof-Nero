import Q484.General.DenseSelection
import Q484.Upper.Actual
import Q484.MovingCompare.JetFamily
import Q484.Scales.Paper

namespace Q484.NodeVary
open Q484.General Q484.MovingCompare
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Only stages satisfying the sampling constraints require a global lift.
The lift may depend on the graph tested at that stage. -/
theorem stoppingComparison {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {initial : Set (κ → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (sub : ∀ᶠ r in atTop, P r ⊆ primeWindowSet (window b r (j r)))
    (hb : 0 < b) (hk : 0 < k) {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (deg : ℕ)
    {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ r, Field (L r)] [∀ r, NumberField (L r)]
    [∀ r, Algebra K (L r)] [∀ r, IsScalarTower ℚ K (L r)]
    [∀ r, FiniteDimensional K (L r)] [∀ r, IsGalois K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] :
    let F := fun r => Q484.General.stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (κ → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l))
      (ρ : ∀ r, ∀ l : ↥(P r), (L r ≃ₐ[K] L r) →*
        ((κ → ZMod l.val) ≃ₗ[ZMod l.val] (κ → ZMod l.val))),
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (L r ≃ₐ[K] L r) →* CoordinateAut κ (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          let event := fun g : L r ≃ₐ[K] L r => FrequencyBudget
            ((samplingSubgroup e (P r) haux hdv (fun l => pulledGraph (h r l) (z l))).map
              (σ g).toAddEquiv.toAddMonoidHom)
            ((integralSolutions (F r)).toAddSubgroup.map (reduceIntegral (N r)))
            ((window b r (j r)) ^ (Q484.Scales.count b r (j r)))
          let m := sampledIndex (F r) (P r) (q r)
          (badSet event).Nonempty → Nonempty (JetInput event (auxU k m) m deg
            ((m:ℝ) * smoothR m^C) (precision a m (degree b r (j r))))) →
      ∀ᶠ r in atTop, ∀ z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l,
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (h r) (ρ r)
            (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (L r ≃ₐ[K] L r)).card ≤
            (Module.finrank ℚ K : ℝ) * (degree b r (j r) : ℝ)^(-a) := by
  intro F N W B h ρ models
  have hj := sel.mono fun _ hr => hr.stage
  have hy := along_stages hj (P := fun r i => 0 < window b r i)
    (fun i _ => (window_top hb i).eventually (eventually_gt_atTop 0))
  let m := fun r => sampledIndex (F r) (P r) (q r)
  have scale : PaperScale m (fun r => degree b r (j r)) := conditioned_scales (F := F) (P := P) (q := q) (k := k) (p := p)
    (e := e) (x := x) hb hj (sel.mono fun _ hs => hs.sampling)
  filter_upwards [sel,sub,models,hy,eventually_gt_atTop 0,
    moving_cost_profile scale hk ha C, scale.m_top.eventually (field_cost hk deg),
    (scale.U_R k 1 hC).def zero_lt_one, scale.m_top.eventually (eventually_ge_atTop 1),
    ((U_top hk).comp scale.m_top).eventually (eventually_ge_atTop 106)]
    with r hs hp hm hw hr cost hfield hu hm1 hU
  intro z
  obtain ⟨_,_,_,_,_,hN,haux,hdv,_⟩ := hs.sampling
  let _ : NeZero (N r) := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨σ,hσ,cert⟩ := hm haux hdv z
  have hc : 0 < Q484.Scales.count b r (j r) := pow_pos hr _
  rw [show ρ r = fun l => reduceRepresentation (hdv l) σ from funext hσ]
  refine (actual_event_upper e (P r) haux hdv (F r) (B r) (h r) σ _ z _
    hc hw (fun _ hl => (primeWindow_mem (hp hl)).1.le) _
    (Module.finrank ℚ (L r) : ℝ) _ (Q484.Quant.orbit_degree K (L r)) ?_).le
  intro s adm
  let event := fun g : L r ≃ₐ[K] L r => FrequencyBudget
    ((samplingSubgroup e (P r) haux hdv (fun l => pulledGraph (h r l) (z l))).map
      (σ g).toAddEquiv.toAddMonoidHom)
    ((integralSolutions (F r)).toAddSubgroup.map (reduceIntegral (N r)))
    ((window b r (j r)) ^ (Q484.Scales.count b r (j r)))
  have hsub : s ⊆ badSet event := fun g hg => mem_filter.mpr ⟨mem_univ _,adm g hg⟩
  by_cases he : (badSet event).Nonempty
  · obtain ⟨v⟩ := cert he
    have hr' := Real.rpow_pos_of_pos (smoothR_pos (m r)) C
    have hsmall : (auxU k (m r) : ℝ) ≤ smoothR (m r)^C := by
      simpa only [Real.norm_eq_abs, Real.rpow_one, one_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ auxU k (m r) by positivity), abs_of_pos hr'] using hu
    have hw' := hsmall.trans (le_mul_of_one_le_left hr'.le
      (show (1 : ℝ) ≤ m r by exact_mod_cast hm1))
    obtain ⟨_,hK,hf,hd',_⟩ := hfield (L r) 0 _ v.hK (Nat.zero_le _) v.hdisc hw'
    obtain ⟨R⟩ := v.realize hU hK hf hd'
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hsub))
      (NodeData.upper event _ (Classical.choice (R.build cost he)))
  · have hs0 : s = ∅ := not_nonempty_iff_eq_empty.mp (fun h => he (h.mono hsub))
    rw [hs0,card_empty,Nat.cast_zero]
    have hdg : 0 < degree b r (j r) := pow_pos hw _
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hdg) _)
      (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := L r))

end Q484.NodeVary

