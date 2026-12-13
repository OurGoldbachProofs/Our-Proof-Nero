import Mathlib
open scoped InnerProductSpace
namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
private theorem almost_null (A : H →L[ℂ] H) (C : ℝ)
    (bound : ∀ (n : ℕ) (e : Fin n → H), Orthonormal ℂ e → ∑ i, ‖A (e i)‖ ^ 2 ≤ C)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧
      ∀ x ∈ Vᗮ, ‖x‖ = 1 → ‖A x‖ ≤ δ := by
  classical
  by_contra! h
  have build (n : ℕ) : ∃ e : Fin n → H, Orthonormal ℂ e ∧ ∀ i, δ < ‖A (e i)‖ := by
    induction n with
    | zero =>
      exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨e, he, hm⟩ := ih
      obtain ⟨x, hx, nx, ax⟩ := h (Submodule.span ℂ (Set.range e))
        (FiniteDimensional.span_of_finite ℂ (Set.finite_range e))
      have hx' (i : Fin n) : ⟪e i, x⟫_ℂ = 0 :=
        hx _ (Submodule.subset_span ⟨i,rfl⟩)
      refine ⟨Fin.cons x e, ⟨?_, ?_⟩, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using nx
        | succ i => simpa using he.1 i
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hij rfl).elim
        · simpa using (inner_eq_zero_symm.mp (hx' _))
        · simpa using hx' _
        · exact he.2 (fun e => hij (congrArg Fin.succ e))
      · intro i
        cases i using Fin.cases with
        | zero => simpa using ax
        | succ i => simpa using hm i
  obtain ⟨n, hn⟩ := exists_nat_gt (C / δ ^ 2)
  obtain ⟨e, he, hm⟩ := build n
  apply (not_le_of_gt ((div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp hn))
  calc
    (n : ℝ) * δ ^ 2 = ∑ _i : Fin n, δ^2 := by simp
    _ ≤ ∑ i, ‖A (e i)‖ ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hd.le (hm i).le _
    _ ≤ C := bound n e he
theorem compact_of_bessel (A : H →L[ℂ] H) (C : ℝ)
    (bound : ∀ (n : ℕ) (e : Fin n → H), Orthonormal ℂ e → ∑ i, ‖A (e i)‖ ^ 2 ≤ C) :
    IsCompactOperator A := by
  classical
  let S := { B : H →L[ℂ] H | IsCompactOperator B }
  have hs : IsClosed S := isClosed_setOfPred_isCompactOperator
  suffices A ∈ closure S by rwa [hs.closure_eq] at this
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hd := half_pos hε
  obtain ⟨V, hV, hv⟩ := almost_null A C bound _ (half_pos hd)
  let _ : ProperSpace V := FiniteDimensional.proper ℂ V
  refine ⟨A.comp (V.subtypeL.comp V.orthogonalProjectionOnto), ?_, ?_⟩
  · have h : IsCompactOperator V.orthogonalProjectionOnto :=
      isCompactOperator_of_locallyCompactSpace_dom V.orthogonalProjectionOnto
    exact (h.clm_comp V.subtypeL).clm_comp A
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_bound _ hd.le
  intro y
  let x := y - V.starProjection y
  have hx : x ∈ Vᗮ := V.sub_starProjection_mem_orthogonal y
  have small : ‖x‖ ≤ 2 * ‖y‖ := by
    exact (norm_sub_le y (V.starProjection y)).trans (by linarith [V.norm_starProjection_apply_le y])
  change ‖A y - A (V.starProjection y)‖ ≤ _
  rw [← map_sub]
  change ‖A x‖ ≤ _
  refine le_trans (b := ε / 2 / 2 * ‖x‖) ?_ ?_
  swap
  · nlinarith [mul_le_mul_of_nonneg_left small (half_pos hd).le]
  by_cases hx0 : x = 0
  · simp [hx0]
  have pos := norm_pos_iff.mpr hx0
  have hh := hv ((‖x‖ : ℂ)⁻¹ • x) (Vᗮ.smul_mem _ hx) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, inv_mul_cancel₀ pos.ne'])
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos,
    inv_mul_le_iff₀ pos, mul_comm] at hh
  exact hh
#print axioms compact_of_bessel
end Sym.Average
