import Q473Plus.Exact.CharacterFixed
import Q473Plus.Exact.ConstituentLattice
namespace Q473Plus.Exact
open Module Matrix
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))

theorem character_closure (h : ℕ) (x : N → PadicCharacters p) :
    x ∈ characterFixed H h ↔ ∀ g ∈ closedLevel H h,
      (fun i => ∑ j, g.val.val i j • x j) = x := by
  constructor
  · intro hx
    choose y hy using fun j => (scalarIntegers p).mkQ_surjective (x j)
    let q := (scalarIntegers p).mkQ
    have eq (g : H) (i : N) :
        q (∑ j, (g.val.val i j : ℚ_[p]) * y j - y i) = ∑ j, g.val.val i j • x j - x i := by
      rw [map_sub,map_sum,show q (y i) = x i from hy i]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      change q (g.val.val i j • y j) = _
      rw [map_smul,show q (y j) = x j from hy j]
    have closed : IsClosed (scalarIntegers p : Set ℚ_[p]) :=
      (isCompact_range (show Continuous (Algebra.linearMap ℤ_[p] ℚ_[p]) from continuous_subtype_val)).isClosed
    intro g hg
    funext i
    let f := fun b : H => ∑ j, (b.val.val i j : ℚ_[p]) * y j - y i
    have c : Continuous f := by
      apply Continuous.sub _ continuous_const
      apply continuous_finsetSum
      intro j _
      have t : Continuous (fun b : H => b.val.val) :=
        Units.continuous_val.comp continuous_subtype_val
      exact (continuous_subtype_val.comp (t.matrix_elem i j)).mul continuous_const
    have sub : (Subgroup.derivedSeries H h : Set H) ⊆ f ⁻¹' (scalarIntegers p : Set ℚ_[p]) := by
      intro b hb
      change f b ∈ scalarIntegers p
      apply (Submodule.Quotient.mk_eq_zero (scalarIntegers p)).mp
      exact (eq b i).trans (sub_eq_zero.mpr (congrFun (hx b hb) i))
    have mem := closure_minimal sub (closed.preimage c) hg
    exact sub_eq_zero.mp ((eq g i).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr mem))
  · exact fun hx g hg => hx g (subset_closure hg)
end Q473Plus.Exact
