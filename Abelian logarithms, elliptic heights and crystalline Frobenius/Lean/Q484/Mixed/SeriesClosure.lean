import Q484.Mixed.MaskMatrix

namespace Q484.Mixed
open MvPolynomial

variable {K F L V X I : Type} [Field K] [Field F] [Field L]

theorem polynomial_eval_mem (C : Subfield L) (σ : F →+* L)
    (hσ : ∀ b, σ b ∈ C) (x : V → L) (hx : ∀ i, x i ∈ C)
    (P : MvPolynomial V F) : eval x (MvPolynomial.map σ P) ∈ C := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, eval_C]
    exact hσ c
  | add P Q hp hq =>
    rw [map_add, map_add]
    exact C.add_mem hp hq
  | mul_X P i hp =>
    rw [map_mul, map_mul, MvPolynomial.map_X, eval_X]
    exact C.mul_mem hp (hx i)

/-- The evaluated series remains in the same closed receiving field as
the coefficient image and the evaluation coordinates. -/
theorem series_mem [TopologicalSpace L] [Algebra K F] [Algebra K L]
    (C : Subfield L) (hC : IsClosed (C : Set L)) (σ : F →ₐ[K] L)
    (hσ : ∀ b, σ b ∈ C) (x : V → L) (hx : ∀ i, x i ∈ C)
    (P : ℕ → MvPolynomial V F) {z : L}
    (hs : HasSum (fun h => eval x (MvPolynomial.map σ.toRingHom (P h))) z) :
    z ∈ C := by
  apply hC.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  exact C.sum_mem fun h _ => polynomial_eval_mem C σ.toRingHom hσ x hx (P h)

theorem matrix_sum_mem (C : Subfield L) (s : Finset I) (M : I → Matrix X X L)
    (hm : ∀ t ∈ s, ∀ i j, M t i j ∈ C) (i j : X) :
    (∑ t ∈ s, M t) i j ∈ C := by
  rw [Matrix.sum_apply]
  exact C.sum_mem fun t ht => hm t ht i j

theorem mask_matrix_mem (C : Subfield L) (mask : X → X → Prop) (M : Matrix X X L)
    (hm : ∀ i j, M i j ∈ C) (i j : X) : maskMatrix mask M i j ∈ C := by
  classical
  by_cases h : mask i j
  · simpa [maskMatrix, h] using hm i j
  · simp [maskMatrix, h]

theorem mask_sum_mem (C : Subfield L) (mask : X → X → Prop)
    (s : Finset I) (M : I → Matrix X X L)
    (hm : ∀ t ∈ s, ∀ i j, M t i j ∈ C) (i j : X) :
    maskMatrix mask (∑ t ∈ s, M t) i j ∈ C :=
  mask_matrix_mem C mask _ (matrix_sum_mem C s M hm) i j

/-- A mixed polynomial relation descends once each coordinate is in the
intermediate field. No closure hypothesis is needed for this finite step. -/
theorem sum_elim_aeval_zero [Algebra K L] (C : IntermediateField K L)
    (v : V → L) (w : I → L) (hv : ∀ i, v i ∈ C) (hw : ∀ i, w i ∈ C)
    (P : MvPolynomial (V ⊕ I) K) (h : aeval (Sum.elim v w) P = 0) :
    aeval (Sum.elim (fun i => (⟨v i, hv i⟩ : C))
      (fun i => (⟨w i, hw i⟩ : C))) P = 0 := by
  let y : V ⊕ I → C := Sum.elim (fun i => ⟨v i, hv i⟩) (fun i => ⟨w i, hw i⟩)
  have he : C.val.comp (aeval (R := K) y) = aeval (R := K) (Sum.elim v w) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    cases i <;> rfl
  apply Subtype.ext
  exact (DFunLike.congr_fun he P).trans h

end Q484.Mixed
