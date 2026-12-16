import Q473Plus.Exact.Restriction
namespace Q473Plus.Exact
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : G →* Module.End K V)

def CompletelyReducible : Prop :=
  ∀ P : Submodule K V, stableUnder ρ ⊤ P →
    ∃ Q : Submodule K V, stableUnder ρ ⊤ Q ∧ IsCompl P Q

theorem simple_cover (h : CompletelyReducible ρ) :
    (⨆ W : {W // simpleUnder ρ ⊤ W}, W.val) = ⊤ := by
  let S := ⨆ W : {W // simpleUnder ρ ⊤ W}, W.val
  have st : stableUnder ρ ⊤ S := by
    intro g hg
    unfold S
    rw [Submodule.map_iSup]
    exact iSup_le fun W => (W.property.2.1 g hg).trans (le_iSup (fun W : {W // simpleUnder ρ ⊤ W} => W.val) W)
  obtain ⟨Q,sq,cq⟩ := h S st
  change S = ⊤
  by_contra bad
  have ne : Q ≠ ⊥ := by
    intro e
    have t := cq.sup_eq_top
    rw [e,sup_bot_eq] at t
    exact bad t
  let P := fun W : Submodule K V => W ≤ Q ∧ W ≠ ⊥ ∧ stableUnder ρ ⊤ W
  obtain ⟨W,⟨le,hn,hs⟩,minimal⟩ := exists_minimal_of_wellFoundedLT P ⟨Q,le_rfl,ne,sq⟩
  have sw : simpleUnder ρ ⊤ W := ⟨hn,hs,fun T ht nt st' =>
    minimal ⟨ht.trans le,nt,st'⟩ ht⟩
  have sub : W ≤ S := le_iSup (fun U : {U // simpleUnder ρ ⊤ U} => U.val) ⟨W,sw⟩
  exact hn (le_bot_iff.mp (cq.disjoint sub le))
end Q473Plus.Exact
