import Q484.MovingCompare.LatticeRetract
import Q484.Stopping.RationalIndex

namespace Q484.Criterion

open Q484.Stopping

/-- An integral retraction for the prescribed basis, without a change
of columns. The full column span is retained for modular reduction. -/
theorem columnSplit {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (V : Submodule ℚ (κ → ℚ)) (B : Module.Basis ι ℤ (rationalLattice V)) :
    ∃ A : Matrix κ ι ℤ, ∃ D : Matrix ι κ ℤ,
      (∀ i j, A i j = (B j).val i) ∧ D * A = 1 ∧
      Submodule.span ℤ (Set.range A.col) = rationalLattice V := by
  obtain ⟨p, hp⟩ : ∃ p : (κ → ℤ) →ₗ[ℤ] rationalLattice V,
      ∀ x : rationalLattice V, p x.val = x := Q484.MovingCompare.lattice_retract V
  let A : Matrix κ ι ℤ := Matrix.of fun i j => (B j).val i
  let f := B.equivFun.toLinearMap.comp p
  refine ⟨A, LinearMap.toMatrix' f, fun _ _ => rfl, ?_, ?_⟩
  · ext i j
    change (Matrix.mulVec (LinearMap.toMatrix' f) (B j).val) i = _
    have h : Matrix.mulVec (LinearMap.toMatrix' f) (B j).val = f (B j).val := by
      change Matrix.toLin' (LinearMap.toMatrix' f) (B j).val = _
      rw [Matrix.toLin'_toMatrix']
    rw [h]
    change B.equivFun (p (B j).val) i = _
    rw [hp]
    simp [Module.Basis.equivFun_apply, Matrix.one_apply, eq_comm]
  · have h := congrArg (Submodule.map (rationalLattice V).subtype) B.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      Submodule.range_subtype] at h
    exact h

end Q484.Criterion
