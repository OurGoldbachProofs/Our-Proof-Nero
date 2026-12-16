import Q484.Stopping.Distance

namespace Q484.Height
open Q484.Stopping

/-- Retain the integral pivot and its bounds before applying the correction. -/
theorem stage_pivot {κ : Type*} [Fintype κ]
    (S : Set (κ → ℤ)) (h : κ → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ)
    (j R : ℕ) (δ : ℝ) (hs : ∀ g ∈ S, integralForm ℂ g h = 0)
    (hb : ∀ g ∈ stageForms S h H ε j, ∀ a, (g a).natAbs ≤ R)
    (hδ : 0 ≤ δ) (he : ∀ l < j, ε l ≤ δ) :
    ∃ (rows : ℕ) (T : (κ → ℂ) →ₗ[ℂ] (Fin rows → ℂ))
      (E : (Fin rows → ℂ) →ₗ[ℂ] (κ → ℂ))
      (A : Matrix (Fin rows) (Fin rows) ℂ) (R' : ℝ),
      (∀ x, T x = 0 → x ∈ equationSpace ℂ (stageForms S h H ε j)) ∧
      (∀ y, T (E y) = A.mulVec y) ∧
      (∀ y, ‖E y‖ ≤ ‖y‖) ∧ 1 ≤ ‖A.det‖ ∧ 0 ≤ R' ∧
      (∀ i l, ‖A.adjugate i l‖ ≤ R') ∧ ‖T h‖ ≤ δ ∧
      (rows : ℝ) * (R' * δ) ≤
      (Fintype.card κ : ℝ) * (((Fintype.card κ).factorial : ℝ) *
        ((R : ℝ)+1) ^ Fintype.card κ * δ) := by
  classical
  obtain ⟨n,f,hf,hli,hspan⟩ := rowBasis (stageForms S h H ε j)
  obtain ⟨e,heq⟩ := integralForm_column_basis f hli
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i a => f i (e a)
  have hne : A.det ≠ 0 := by
    intro hz
    apply heq
    change (A.map (Int.castRingHom ℂ)).det = 0
    have hdet : (Int.castRingHom ℂ) A.det = (A.map (Int.castRingHom ℂ)).det :=
      (Int.castRingHom ℂ).map_det A
    rw [← hdet, hz, map_zero]
  obtain ⟨hd,ha⟩ := pivot_cofactor_bounds A R hne (fun i a => hb _ (hf i) (e a))
  have hsp : ∀ g ∈ stageForms S h H ε j,
      integralForm ℂ g ∈ Submodule.span ℂ (Set.range (fun i => integralForm ℂ (f i))) := by
    rw [hspan]
    exact fun g hg => Submodule.subset_span ⟨g,hg,rfl⟩
  refine ⟨n, rowMap f, insertPivot e, A.map (Int.castRingHom ℂ),
    (n.factorial : ℝ) * ((R : ℝ)+1)^n, ?_, insertPivot_matrix f e,
    insertPivot_norm e, hd, by positivity, ha, ?_, ?_⟩
  · intro v hv
    apply (equationSpace_iff _ _ _).mpr
    intro g hg
    let N : Submodule ℂ ((κ → ℂ) →ₗ[ℂ] ℂ) :=
      { carrier := {p | p v = 0}
        zero_mem' := rfl
        add_mem' := by
          intro a b ha hb
          change a v = 0 at ha
          change b v = 0 at hb
          change a v + b v = 0
          rw [ha,hb,add_zero]
        smul_mem' := by
          intro c a ha
          change a v = 0 at ha
          change c • a v = 0
          rw [ha,smul_zero] }
    have hsub : Submodule.span ℂ (Set.range (fun i => integralForm ℂ (f i))) ≤ N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun hv i
    exact hsub (hsp g hg)
  · apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i
    change ‖integralForm ℂ (f i) h‖ ≤ δ
    rcases hf i with hm | ⟨l,hl,_,heval⟩
    · rw [hs _ hm,norm_zero]
      exact hδ
    · exact heval.le.trans (he l hl)
  have hn : n ≤ Fintype.card κ := by simpa using Fintype.card_le_of_embedding e
  exact mul_le_mul (Nat.cast_le.mpr hn)
    (mul_le_mul_of_nonneg_right (mul_le_mul
      (Nat.cast_le.mpr (Nat.factorial_le hn))
      (pow_le_pow_right₀ (by simp) hn) (by positivity) (by positivity)) hδ)
    (by positivity) (by positivity)

end Q484.Height

