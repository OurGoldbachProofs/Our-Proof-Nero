import Q484.Stopping.Equation

namespace Q484.Stopping

open Module

theorem integralForm_column_basis {κ : Type*} [Fintype κ] {n : ℕ}
    (f : Fin n → κ → ℤ) (hf : LinearIndependent ℂ (fun i => integralForm ℂ (f i))) :
    ∃ e : Fin n ↪ κ, (Matrix.of fun i j => (f i (e j) : ℂ)).det ≠ 0 := by
  classical
  let M : Matrix (Fin n) κ ℂ := Matrix.of fun i j => (f i j : ℂ)
  have hr : LinearIndependent ℂ M.transpose.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hf c
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, integralForm_apply,
      smul_eq_mul, Finset.mul_sum, ← mul_assoc, LinearMap.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [← Finset.sum_mul]
    change (∑ i, c i * M.transpose.col i j) * x j = 0
    rw [hj, zero_mul]
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range M.col) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    have hr' : LinearIndependent ℂ M.row := hr
    rw [← Matrix.rank_eq_finrank_span_cols, hr'.rank_matrix, finrank_fintype_fun_eq_card]
  let b := Basis.ofSpan hs
  let t := (Pi.basisFun ℂ (Fin n)).indexEquiv b
  have hex : ∀ i : Fin n, ∃ j, M.col j = b (t i) :=
    fun i => Basis.ofSpan_subset hs (Set.mem_range_self (t i))
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro i j h
    exact t.injective (b.injective (by rw [← hg, ← hg, h]))
  refine ⟨⟨g, hinj⟩, ?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  change LinearIndependent ℂ (fun i => M.col (g i))
  simp_rw [hg]
  exact b.linearIndependent.comp t t.injective

end Q484.Stopping
