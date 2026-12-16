import Q484.Main.SelectedSequence

namespace Q484.Mixed
open Q484.Main Q484.Stopping Q484.Scales Q484.Readout Filter
open scoped Classical

theorem conditioned_not_dvd {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {v : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ} {p m n q : ℕ}
    (hP : ∀ l ∈ P, Nat.Prime l) (h : ConditionedAt e v F P p m n q) :
    ¬ p ∣ sampledIndex F P q := by
  obtain ⟨_, _, _, _, _, _, _, _, hs⟩ := h
  have hex (l : ↥P) : ∃ C : Submodule (ZMod l.val) (κ → ZMod l.val),
      IsCompl (reducedEquationLattice l.val F) C := by
    letI : Fact l.val.Prime := ⟨hP l.val l.property⟩
    exact Submodule.exists_isCompl _
  choose C hc using hex
  exact (hs C hc).2.1

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p B d : ℕ}
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}

theorem selected_not_dvd {r j q : ℕ} (hp : p.Prime)
    (h : SelectedAt m τ U v p B d r j q) :
    ¬ p ∣ (sampledIndex (stageSystem m τ U v d (level B d) (cutoff B) r j)
      (primeWindowSet (window B r j)) q) ^ m := by
  have hn := conditioned_not_dvd (fun _ hl => (primeWindow_mem hl).2.2) h.sampling
  exact fun hd => hn (hp.dvd_of_dvd_pow hd)

theorem eventually_selected_not_dvd {j q : ℕ → ℕ} (hp : p.Prime)
    (h : ∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r)) :
    ∀ᶠ r in atTop, ¬ p ∣ (sampledIndex
      (stageSystem m τ U v d (level B d) (cutoff B) r (j r))
      (primeWindowSet (window B r (j r))) (q r)) ^ m :=
  h.mono fun _ hr => selected_not_dvd hp hr

end Q484.Mixed
