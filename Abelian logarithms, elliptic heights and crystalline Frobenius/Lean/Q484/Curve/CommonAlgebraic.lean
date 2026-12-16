import Q484.Curve.AlgebraicPart

namespace Q484.Curve
open Module MvPolynomial

variable {k K F ρ A : Type*} [Field k] [Infinite k] [Field K] [Field F]
  [Algebra k K] [Algebra k F] [Fintype ρ] [AddCommGroup A]

private theorem image_columns {S : Set A} {n : ℕ}
    (M : Matrix ρ S (MvPolynomial (Fin n) k)) (x : Fin n → K)
    (L : A →+ (ρ → K)) (he : M.map (aeval x) = Matrix.of (fun i (j : S) => L j i)) :
    columnsAt M x = Submodule.span K (L '' S) := by
  have h (j : S) : (fun i => aeval x (M i j)) = L j := by
    funext i
    exact congrArg (fun m : Matrix ρ S K => m i j) he
  unfold columnsAt
  congr 1
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j.val,j.property,(h j).symm⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,hj⟩,h ⟨j,hj⟩⟩

/-- A single finite choice of algebraic points spans at both places.
The two algebraic parts then coincide by the maximal-rank column test. -/
theorem common_algebraic_vectors (Γ : AddSubgroup A)
    (L : A →+ (ρ → K)) (N : A →+ (ρ → F))
    (params : ∀ S : Set A, S.Finite →
      ∃ (n : ℕ) (M : Matrix ρ S (MvPolynomial (Fin n) k))
        (x : Fin n → K) (y : Fin n → F),
        AlgebraicIndependent k x ∧ AlgebraicIndependent k y ∧
        M.map (aeval x) = Matrix.of (fun i (j : S) => L j i) ∧
        M.map (aeval y) = Matrix.of (fun i (j : S) => N j i)) :
    ∀ v : ρ → k, algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A)) ↔
      algebraMap k F ∘ v ∈ Submodule.span F (N '' (Γ : Set A)) := by
  classical
  obtain ⟨S,hs,hg,hb⟩ := fixed_columns Γ L K
  obtain ⟨T,ht,hi,hc⟩ := fixed_columns Γ N F
  letI := (hs.union ht).fintype
  obtain ⟨n,M,x,y,hx,hy,he,hf⟩ := params (S ∪ T) (hs.union ht)
  have left : columnsAt M x = Submodule.span K (L '' (Γ : Set A)) := by
    rw [image_columns M x L he]
    refine le_antisymm (Submodule.span_mono (Set.image_mono (Set.union_subset hg hi))) ?_
    rw [← hb]
    exact Submodule.span_mono (Set.image_mono Set.subset_union_left)
  have right : columnsAt M y = Submodule.span F (N '' (Γ : Set A)) := by
    rw [image_columns M y N hf]
    refine le_antisymm (Submodule.span_mono (Set.image_mono (Set.union_subset hg hi))) ?_
    rw [← hc]
    exact Submodule.span_mono (Set.image_mono Set.subset_union_right)
  have e := generic_rank_eq M hx hy
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at e
  change finrank K (columnsAt M x) = finrank F (columnsAt M y) at e
  intro v
  rw [← left, ← right]
  exact (algebraic_part_test M hx v).trans (by rw [e]; exact (algebraic_part_test M hy v).symm)

end Q484.Curve
