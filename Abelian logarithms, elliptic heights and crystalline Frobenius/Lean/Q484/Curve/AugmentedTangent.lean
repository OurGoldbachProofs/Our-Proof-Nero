import Q484.Curve.Vertical

namespace Q484.Curve
open Module MvPolynomial

variable {k K σ τ ρ ι : Type*} [Field k] [Infinite k] [Field K] [Algebra k K]
    [Fintype ρ] [Fintype ι]

/-- On the augmented cyclic closure only one independent logarithm tuple
is needed. At the generic point the added vector belongs to the original
column span, so every algebraic specialization satisfies the same bound. -/
theorem augmented_tangent_rank
    (M : Matrix ρ ι (MvPolynomial σ k)) (x : σ → K)
    (N : Matrix ρ (Option ι) (MvPolynomial τ k)) (u : τ → K)
    (hu : AlgebraicIndependent k u)
    (original : ∀ i j, aeval u (N i (some j)) = aeval x (M i j))
    (added : (fun i => aeval u (N i none)) ∈ columnsAt M x)
    (y : σ → k) (z : ρ → k) (v : τ → k)
    (base : ∀ i j, aeval v (N i (some j)) = aeval y (M i j))
    (last : ∀ i, aeval v (N i none) = z i) :
    finrank k (columnsAt M y ⊔ Submodule.span k {z} : Submodule k (ρ → k)) ≤
      finrank K (columnsAt M x) := by
  have upper : columnsAt N u ≤ columnsAt M x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    cases j with
    | none => exact added
    | some j => exact Submodule.subset_span ⟨j, funext fun i => (original i j).symm⟩
  have lower : columnsAt M y ⊔ Submodule.span k {z} ≤ columnsAt N v := by
    refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨j,rfl⟩
      exact ⟨some j,funext fun i => base i j⟩
    · intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact ⟨none,funext last⟩
  have e := (generic_rank_test N hu _).mp le_rfl v
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at e
  exact (Submodule.finrank_mono lower).trans (e.trans (Submodule.finrank_mono upper))

theorem vertical_of_augmented_parameters
    (M : Matrix ρ ι (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (N : Matrix ρ (Option ι) (MvPolynomial τ k)) {u : τ → K}
    (hu : AlgebraicIndependent k u)
    (original : ∀ i j, aeval u (N i (some j)) = aeval x (M i j))
    (added : (fun i => aeval u (N i none)) ∈ columnsAt M x)
    (T : Submodule k ((σ → k) × (ρ → k))) (U : Submodule k (ρ → k))
    (onto : ∀ y, ∃ z, (y, z) ∈ T)
    (vertical : ∀ w ∈ U, ((0 : σ → k), w) ∈ T)
    (param : ∀ y z, (y,z) ∈ T → ∃ v : τ → k,
      (∀ i j, aeval v (N i (some j)) = aeval y (M i j)) ∧
      ∀ i, aeval v (N i none) = z i) :
    ∀ w ∈ U, (fun i => algebraMap k K (w i)) ∈ columnsAt M x := by
  apply vertical_algebraic M hx U
  apply projection_fibre_bound M x T U onto vertical
  intro y z h
  obtain ⟨v,hb,hl⟩ := param y z h
  exact augmented_tangent_rank M x N u hu original added y z v hb hl

end Q484.Curve
