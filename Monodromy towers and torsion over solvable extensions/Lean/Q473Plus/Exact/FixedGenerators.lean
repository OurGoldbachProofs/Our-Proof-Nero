import Q473Plus.Exact.DirectSplit
open Set Module Matrix Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

theorem fixed_generators (C : Set H) :
    ∃ (k : ℕ) (f : Fin k → N → ℚ_[p]), differencesOn (rationalTranspose H) Lat C =
      Submodule.span ℤ_[p] (Set.range f) := by
  let a := fun g : C => (Matrix.toLin' g.val.val.valᵀ)
  have eq : (differenceLattice a).map integralInclusion =
      differencesOn (rationalTranspose H) Lat C := by
    apply difference_inclusion
    intro g x
    exact transpose_integral H 0 ⟨g.val,by simp⟩ x
  rw [← eq]
  obtain ⟨k,f,h⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    ((IsNoetherian.noetherian (differenceLattice a)).map integralInclusion)
  exact ⟨k,f,h.symm⟩
end Q473Plus.Exact
