import Q484.Curve.StackedGeneric

namespace Q484.Curve
open Module
open scoped Classical
noncomputable section
variable {F L I : Type*} [Field F] [Field L] [Algebra F L]
    {D M : I → Type*} [∀ i, DivisionRing (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module (D i) (M i)]
    (m n d : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)] (a : (Σ i, σ i) → ℕ)

private def splitIndex :
    (Σ j : Σ i, σ i, Fin (m j.1 * n j.1) × Fin (a j)) ≃
      (Σ i, Fin (m i) × (Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩))) where
  toFun z := ⟨z.1.1, (finProdFinEquiv.symm z.2.1).1,
    ⟨z.1.2, (finProdFinEquiv.symm z.2.1).2, z.2.2⟩⟩
  invFun z := ⟨⟨z.1,z.2.2.1⟩, finProdFinEquiv (z.2.1,z.2.2.2.1), z.2.2.2.2⟩
  left_inv := by
    rintro ⟨⟨i,s⟩,u,p⟩
    simp
    exact (finProdFinEquiv (m := m i) (n := n i)).apply_symm_apply u
  right_inv := by
    rintro ⟨i,u,⟨s,v,p⟩⟩
    simp

set_option maxHeartbeats 1400000 in
theorem stackedBasisGeneric
    (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
    (log : ∀ i, M i →+ (Fin (d i) → L))
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (stack : ∀ j : Σ i, σ i, Matrix (Fin (m j.1 * n j.1)) (Fin (a j)) L)
    (q : ∀ j : Σ i, σ i, M j.1 →+ Matrix (Fin (n j.1)) (Fin (a j)) L)
    (hs : ∀ j u v, stack j (finProdFinEquiv (u,v)) = q j (P j.1 u) v)
    (hq : ∀ j u v p, q j (P j.1 u) v p = ∑ k,
      algebraMap F L (T j.1 (Pi.single k 1) ⟨j.2,v,p⟩) * log j.1 (P j.1 u) k)
    (h : AlgebraicIndependent F (fun z : Σ i, Fin (m i) × Fin (d i) =>
      log z.1 (P z.1 z.2.1) z.2.2)) :
    AlgebraicIndependent F (fun s : Σ j : Σ i, σ i, Fin (m j.1 * n j.1) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2) := by
  refine stackedGenericSelect m d (fun i => Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩))
    (fun i => LinearMap.toMatrix' (T i).toLinearMap)
    (fun i => LinearMap.toMatrix' (T i).symm.toLinearMap) ?_
    (fun i u => log i (P i u)) h a (fun j => m j.1 * n j.1)
    stack (splitIndex m n σ a).toEmbedding ?_
  · intro i
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  · rintro ⟨⟨i,s⟩,w,p⟩
    obtain ⟨⟨u,v⟩,rfl⟩ := (finProdFinEquiv (m := m i) (n := n i)).surjective w
    simp only [splitIndex, Equiv.toEmbedding_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    simp only [hs]
    exact hq ⟨i,s⟩ u v p

end
end Q484.Curve
