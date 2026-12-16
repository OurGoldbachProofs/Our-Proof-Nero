import Q484.Upper.PhysicalWindow
import Q484.Main.UniformGraphs

namespace Q484.Stopping
open Q484.Main Q484.Upper Q484.Scales Q484.Readout Filter
open scoped Classical

set_option maxHeartbeats 2300000 in
theorem selected_node_window {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hk : 0 < k) (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r))
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ r in atTop,
      let F := stageSystem k τ U v d (level b d) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let m := sampledIndex F P (q r)
      let N := m ^ k
      let e : Fin k → Letter ι := fun _ => Sum.inl ()
      0 < Scales.count b r (j r) ∧ 0 < window b r (j r) ∧
      (∀ l ∈ P, window b r (j r) ≤ l) ∧
      PhysicalWindow (auxU k m) m (degree b r (j r)) (1/(b:ℝ))
        ((m:ℝ)*smoothR m^C) ((m:ℝ)*smoothR m^(C+1)) ∧
      0 < N ∧ ∀ [NeZero N] (haux : q r ∣ N) (hdv : ∀ l : ↥P, l.val ∣ N)
        (B : ∀ l : ↥P, Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
        (hB : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (B l))
        (z : ∀ l : ↥P, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
        let S := samplingSubgroup e P haux hdv (fun l => pulledGraph (hB l) (z l))
        S.index = m ∧ ¬ p ∣ m ∧ ∀ [Fintype S], sampledBounds (sample k τ U v) m k N S := by
  have hw := physicalWindow (selected_scales hb hs).1 hk
    (show 0 < 1/(b:ℝ) by positivity) hC
  filter_upwards [hs,hw,eventually_gt_atTop 0] with r hr hwin hr0
  intro F P m N e
  obtain ⟨_,_,_,_,_,hN,_,_,hop⟩ := hr.sampling
  refine ⟨pow_pos hr0 _,pow_pos hr0 _,fun l hl => (primeWindow_mem hl).1.le,hwin,hN,?_⟩
  intro nz haux hdv B hB z S
  obtain ⟨hi,hp,hA⟩ := hop (fun l => pulledGraph (hB l) (z l))
    (fun l => pulledGraph_complement (hB l) (z l))
  exact ⟨hi,hp,fun {ft} => @hA nz ft⟩

end Q484.Stopping
