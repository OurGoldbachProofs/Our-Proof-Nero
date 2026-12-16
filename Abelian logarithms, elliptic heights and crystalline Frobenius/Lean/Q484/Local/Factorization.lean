import Q484.Local.Minor
import Q484.Local.Maximum

namespace Q484.Local
open Matrix Module

variable {K I J : Type*} [NormedField K] [Fintype I] [Fintype J] [DecidableEq J]

/-- Restriction to the chosen rows has a left inverse on the selected
column space. Rank equality then extends reconstruction to every column. -/
theorem fullMinorFactorization (E : Matrix I I K) (r c : J → I)
    (hr : E.rank = Fintype.card J)
    (hd : (E.submatrix r c).det ≠ 0)
    (hm : ∀ i j, ‖((E.submatrix r c).updateCol i (fun a => E (r a) j)).det‖ ≤
      ‖(E.submatrix r c).det‖) :
    ∃ B : Matrix J I K, E = E.submatrix id c * B ∧ ∀ i j, ‖B i j‖ ≤ 1 := by
  let A := E.submatrix id c
  let M := E.submatrix r c
  have left (x : J → K) : M⁻¹ *ᵥ (M *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  have inj : Function.Injective A.mulVecLin := by
    intro x y h
    have e : M *ᵥ x = M *ᵥ y := funext fun a => congrFun h (r a)
    exact (left x).symm.trans ((congrArg (fun z => M⁻¹ *ᵥ z) e).trans (left y))
  have ra : A.rank = Fintype.card J := by
    change finrank K (LinearMap.range A.mulVecLin) = _
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi]
  have spans : Submodule.span K (Set.range A.col) = Submodule.span K (Set.range E.col) := by
    rw [Matrix.rank_eq_finrank_span_cols] at ra hr
    apply Submodule.eq_of_le_of_finrank_eq _ (ra.trans hr.symm)
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨c j, rfl⟩
  have recover (v : I → K) (hv : v ∈ Submodule.span K (Set.range A.col)) :
      A *ᵥ (M⁻¹ *ᵥ (fun a => v (r a))) = v := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj : M *ᵥ Pi.single j (1 : K) = fun a => A.col j (r a) := by
        ext a
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, A, M, Matrix.col]
      rw [← hj, left]
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.col]
    | zero =>
      change A *ᵥ (M⁻¹ *ᵥ (0 : J → K)) = 0
      rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
    | add x y _ _ hx hy =>
      change A *ᵥ (M⁻¹ *ᵥ ((fun a => x (r a)) + (fun a => y (r a)))) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hx, hy]
    | smul t x _ hx =>
      change A *ᵥ (M⁻¹ *ᵥ (t • (fun a => x (r a)))) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hx]
  refine ⟨Matrix.of fun i j => (M⁻¹ *ᵥ (fun a => E (r a) j)) i, ?_, ?_⟩
  · ext i j
    have hmem : E.col j ∈ Submodule.span K (Set.range A.col) := by
      rw [spans]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact (congrFun (recover (E.col j) hmem) i).symm
  · intro i j
    exact ((maximalMinorSolution M (fun a => E (r a) j) hd (fun k => hm k j)).2 i).2

theorem maximumMinorFactorization [Nonempty I] (E : Matrix I I K)
    (hr : E.rank = Fintype.card J) (r₀ c₀ : J → I)
    (hd : (E.submatrix r₀ c₀).det ≠ 0) :
    ∃ (c : J → I) (B : Matrix J I K), E = E.submatrix id c * B ∧ ∀ i j, ‖B i j‖ ≤ 1 := by
  obtain ⟨r, c, h, _, hm⟩ := exists_nonsingular_maximum_minor J E r₀ c₀ hd
  exact ⟨c, fullMinorFactorization E r c hr h hm⟩

end Q484.Local
