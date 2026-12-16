import Q473Plus.Exact.FixedRank
namespace Q473Plus.Exact
open Matrix Module
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))

theorem core_stable : stableUnder (rationalAction H) ⊤ (coreSpace H) := by
  rintro g _ _ ⟨x,hx,rfl⟩ h hh
  have e : h*g = g*(g⁻¹*h*g⁻¹⁻¹) := by group
  change (rationalAction H h * rationalAction H g) x = _
  rw [← map_mul,e,map_mul,mul_apply_eq_comp]
  exact congrArg (rationalAction H g) (hx _ ((residualNormal H).conj_mem h hh g⁻¹))

theorem core_simple :
    coreSpace H = ⊥ ↔ ∀ W, simpleUnder (rationalAction H) ⊤ W →
      ¬ (∀ g ∈ residualGroup H, ∀ x ∈ W, rationalAction H g x = x) := by
  constructor
  · intro h W hw kill
    have le : W ≤ coreSpace H := fun x hx g hg => kill g hg x hx
    exact hw.1 (bot_unique (le.trans h.le))
  · intro h
    by_contra ne
    let P := fun W : Submodule ℚ_[p] (N → ℚ_[p]) =>
      W ≤ coreSpace H ∧ W ≠ ⊥ ∧ stableUnder (rationalAction H) ⊤ W
    obtain ⟨W,⟨le,hn,hs⟩,minimal⟩ :=
      exists_minimal_of_wellFoundedLT P ⟨coreSpace H,le_rfl,ne,core_stable H⟩
    exact h W ⟨hn,hs,fun T ht nt st => minimal ⟨ht.trans le,nt,st⟩ ht⟩
      (fun g hg _ hx => le hx g hg)
end Q473Plus.Exact
