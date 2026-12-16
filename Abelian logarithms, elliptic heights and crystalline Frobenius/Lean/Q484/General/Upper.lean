import Q484.General.DenseSelection
import Q484.Upper.NodeData

namespace Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Only stages satisfying the sampling constraints require a global lift.
The lift may depend on the graph tested at that stage. -/
theorem dense_node_upper {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {initial : Set (κ → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (sub : ∀ᶠ r in atTop, P r ⊆ primeWindowSet (window b r (j r)))
    (hb : 0 < b) (a : ℝ)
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
          Nonempty (NodeOrbitData e (P r) haux hdv (F r) (B r) (h r) σ
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((degree b r (j r) : ℝ)^(-a)))) →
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
  filter_upwards [sel,sub,models,hy,eventually_gt_atTop 0] with r hs hp hm hw hr
  intro z
  obtain ⟨_,_,_,_,_,hN,haux,hdv,_⟩ := hs.sampling
  let _ : NeZero (N r) := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨σ,hσ,⟨cert⟩⟩ := hm haux hdv z
  have hc : 0 < Q484.Scales.count b r (j r) := pow_pos hr _
  rw [show ρ r = fun l => reduceRepresentation (hdv l) σ from funext hσ]
  exact NodeOrbitData.upper e (P r) haux hdv (F r) (B r) (h r) σ _ _ z _
    hc hw (fun _ hl => (primeWindow_mem (hp hl)).1.le) cert

end Q484.General
