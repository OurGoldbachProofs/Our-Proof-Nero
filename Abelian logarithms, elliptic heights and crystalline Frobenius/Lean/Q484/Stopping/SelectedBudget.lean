import Q484.Main.SelectedSequence
import Q484.Stopping.SmallerBudget

namespace Q484.Stopping
open Q484.Main Q484.Upper Q484.Scales Q484.Readout Module Filter
open scoped Classical

theorem selected_smaller_budget {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p b d : ℕ}
    (hb : 0 < b) {j q : ℕ → ℕ}
    (hs : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    ∀ᶠ r in atTop,
      let F := stageSystem k τ U v d (level b d) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let N := sampledIndex F P (q r) ^ k
      let e : Fin k → Letter ι := fun _ => Sum.inl ()
      0 < N ∧ ∃ (hqN : q r ∣ N) (hd : ∀ l : ↥P, l.val ∣ N),
        ∀ [NeZero N] (G : Type) [Group G]
          (B : ∀ l : ↥P, Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
          (h : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (B l))
          (σ : G →* CoordinateAut (TensorWord ι k) N) (g : G)
          (z : ∀ l : ↥P, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F)
          (V : Submodule ℚ (TensorWord ι k → ℚ)),
          finrank ℚ V < finrank ℚ (equationSpace ℚ F) →
          FrequencyBudget ((samplingSubgroup e P hqN hd (fun l => pulledGraph (h l) (z l))).map
            (σ g).toAddEquiv.toAddMonoidHom)
            ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (degree b r (j r)) := by
  have hj := hs.mono fun _ h => h.stage
  have hy : ∀ᶠ r in atTop, 4 ≤ window b r (j r) :=
    along_stages hj (P := fun r i => 4 ≤ window b r i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop 4))
  filter_upwards [hs, hy, primeWindow_supply hb hj] with r hr h4 ht
  intro F P N e
  obtain ⟨_,_,_,_,_,hN,hqN,hd,_⟩ := hr.sampling
  refine ⟨hN,hqN,hd,?_⟩
  intro _ G _ B h σ g z V hV
  apply rational_smaller_budget e P hqN hd F B h σ g z V hV
  have hc : 16 * Scales.count b r (j r) ≤ P.card := ht.2
  exact pow_le_product (by omega)
    (fun l hl => ⟨(primeWindow_mem hl).1.le,(primeWindow_mem hl).2.1⟩) (by omega)

end Q484.Stopping
