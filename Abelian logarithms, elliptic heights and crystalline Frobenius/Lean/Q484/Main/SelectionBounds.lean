import Q484.Main.SelectedSequence

namespace Q484.Main
open Q484.Stopping Q484.Scales Q484.Readout Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The prime-to-p property is already available before solving for the
stable graph. It is independent of the choices of complements. -/
theorem selected_bounds {k : ℕ} {τ : ℂ} {U : Matrix I I ℂ} {v : I → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ}
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r := by
  intro F P m
  filter_upwards [h] with r hr
  obtain ⟨_,_,_,_,_,hN,_,_,hall⟩ := hr.sampling
  choose B hB using fun l : ↥(P r) =>
    Submodule.exists_isCompl (reducedEquationLattice l.val (F r))
  exact ⟨hN,(hall B hB).2.1⟩

end Q484.Main

