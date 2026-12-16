import Q473Plus.Elliptic.Coinvariants
import Q473Plus.Elliptic.Cayley
import Q473Plus.Elliptic.Bounded

namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact Matrix
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem derivedTail (N j : ℕ) :
    (Subgroup.derivedSeries (Subgroup.derivedSeries G N) j).map
      (Subgroup.derivedSeries G N).subtype = Subgroup.derivedSeries G (N+j) := by
  induction j with
  | zero =>
    simp [Subgroup.derivedSeries_zero]
    exact le_antisymm (by rintro _ ⟨g,_,rfl⟩; exact g.property)
      (fun g hg => ⟨⟨g,hg⟩,trivial,rfl⟩)
  | succ j ih =>
    rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator,ih,
      Nat.add_succ,Subgroup.derivedSeries_succ]

theorem integral_evaluate (x : Triple ℤ_[p]) (w : Fin 2 → ℤ_[p]) :
    evaluate w (includeTriple x) = integralInclusion ((matrix x).mulVec w) := by
  ext i
  fin_cases i <;>
    simp [evaluate,includeTriple,integralInclusion,matrix,dotProduct,Fin.sum_univ_two]

theorem integral_factor (c : ℤ_[p]) (x : Triple ℤ_[p]) (h : normForm x = c*(1+c))
    (u : ℤ_[p]ˣ) (hu : (u : ℤ_[p]) = 1+c) (w : Fin 2 → ℤ_[p]) :
    evaluate w (includeTriple ((2 : ℤ_[p]) • x)) =
      integralInclusion ((scalarPlus (1+2*c) ((2 : ℤ_[p]) • x)).mulVec
        (correction c x h u hu w) - correction c x h u hu w) := by
  rw [integral_evaluate,correction_apply c x h u hu]

end Q473Plus.Elliptic.Theta
