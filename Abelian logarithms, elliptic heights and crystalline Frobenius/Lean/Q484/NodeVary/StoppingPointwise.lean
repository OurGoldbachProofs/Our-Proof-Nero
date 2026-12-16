import Q484.General.DenseSelection
import Q484.Upper.Actual

namespace Q484.NodeVary
open Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Only stages satisfying the sampling constraints require a global lift.
The lift may depend on the graph tested at that stage. -/
theorem stoppingPointwise {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {initial : Set (κ → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (sub : ∀ᶠ r in atTop, P r ⊆ primeWindowSet (window b r (j r)))
    (hb : 0 < b) (a A : ℝ) {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let F := fun r => Q484.General.stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (κ → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l))
      (ρ : ∀ r, ∀ l : ↥(P r), (G r) →*
        ((κ → ZMod l.val) ≃ₗ[ZMod l.val] (κ → ZMod l.val))),
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : G r → CoordinateAut κ (N r),
          (∀ g l v, residueMap κ (hdv l) (σ g v) = ρ r l g (residueMap κ (hdv l) v)) ∧
          ((univ.filter (fun g : G r => g ≠ 1 ∧ degree b r (j r) ≤
            (((samplingSubgroup e (P r) haux hdv (fun l => pulledGraph (h r l) (z l))).map
              (σ g).toAddEquiv.toAddMonoidHom) ⊔
              (integralSolutions (F r)).toAddSubgroup.map (reduceIntegral (N r))).index)).card : ℝ) <
            (degree b r (j r) : ℝ)^(-a) * (A * (Fintype.card (G r) : ℝ))) →
      ∀ᶠ r in atTop, ∀ z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (h r) (ρ r)
            (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤
            A * (degree b r (j r) : ℝ)^(-a) := by
  intro F N W B h ρ models
  have hj := sel.mono fun _ hr => hr.stage
  have hy := along_stages hj (P := fun r i => 0 < window b r i)
    (fun i _ => (window_top hb i).eventually (eventually_gt_atTop 0))
  filter_upwards [sel,sub,models,hy,eventually_gt_atTop 0] with r hs hp hm hw hr
  intro z
  obtain ⟨_,_,_,_,_,hN,haux,hdv,_⟩ := hs.sampling
  let _ : NeZero (N r) := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨σ,hσ,bound⟩ := hm haux hdv z
  have hc : 0 < Q484.Scales.count b r (j r) := pow_pos hr _
  rw [card_univ, div_le_iff₀ (by positivity : 0 < (Fintype.card (G r) : ℝ))]
  refine le_trans ?_ (bound.le.trans_eq (by ring))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro g hg
  have he := (mem_filter.mp hg).2
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro h1
    subst g
    exact complementEvent_not_one (W r) (B r) (h r) (ρ r) hc z he
  · exact ((actual_event_frequency_test e (P r) haux hdv (F r) (B r) (h r)
      (ρ r) _ g z (σ g).toAddEquiv (hσ g) _ hw
      (fun _ hl => (primeWindow_mem (hp hl)).1.le)).1 he).1

end Q484.NodeVary
