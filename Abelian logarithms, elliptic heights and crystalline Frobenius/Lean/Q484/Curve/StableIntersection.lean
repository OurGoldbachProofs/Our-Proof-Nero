import Q484.Curve.AlgebraicPart

namespace Q484.Curve
open Module MvPolynomial

variable {k K σ ρ τ J : Type*} [Field k] [CharZero k] [Field K]
  [Algebra k K] [Fintype ρ] [Fintype τ]

/-- A Galois-stable family of maximal column spaces has a stable
intersection. Rational projection maps preserve this property. -/
theorem projected_intersection_stable
    (P : Matrix ρ τ (MvPolynomial σ k)) (t : σ → K)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt P y) = finrank K (columnsAt P t)), columnsAt P y)
    (transport : ∀ (s : k ≃ₐ[ℚ] k) (y : σ → k),
      finrank k (columnsAt P y) = finrank K (columnsAt P t) →
      ∃ z : σ → k, finrank k (columnsAt P z) = finrank K (columnsAt P t) ∧
        ∀ j, (fun i => s (aeval z (P i j))) ∈ columnsAt P y)
    (proj : (ρ → k) →ₗ[k] (J → k))
    (rational : ∀ (s : k ≃ₐ[ℚ] k) v, proj (s ∘ v) = s ∘ proj v)
    (s : k ≃ₐ[ℚ] k) (v : J → k) (hv : v ∈ V.map proj) :
    s ∘ v ∈ V.map proj := by
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨s ∘ w, ?_, rational s w⟩
  change w ∈ V at hw
  change s ∘ w ∈ V
  rw [fixedSpace] at hw ⊢
  simp only [Submodule.mem_iInf] at hw ⊢
  intro y hy
  obtain ⟨z, hz, cols⟩ := transport s y hy
  have h := hw z hz
  clear hw
  unfold columnsAt at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact cols j
  | zero =>
    have e : s ∘ (0 : ρ → k) = 0 := by ext; simp
    rw [e]
    exact Submodule.zero_mem _
  | add x y' _ _ hx hy' =>
    have e : s ∘ (x + y') = s ∘ x + s ∘ y' := by ext; simp
    rw [e]
    exact Submodule.add_mem _ hx hy'
  | smul a x _ hx =>
    have e : s ∘ (a • x) = s a • (s ∘ x) := by ext; simp
    rw [e]
    exact Submodule.smul_mem _ _ hx




private theorem rank_conjugate_le (s : k ≃ₐ[ℚ] k) (M N : Matrix ρ τ k)
    (he : ∀ i j, s (M i j) = N i j) : M.rank ≤ N.rank := by
  obtain ⟨L,R,h⟩ := (le_rank_iff_compression M M.rank).mp le_rfl
  apply (le_rank_iff_compression N M.rank).mpr
  refine ⟨L.map s, R.map s, ?_⟩
  have eq : (L * M * R).map s = L.map s * N * R.map s := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, he]
  have hd := RingHom.map_det s.toRingEquiv.toRingHom (L * M * R)
  change s (L * M * R).det = ((L * M * R).map s).det at hd
  rw [eq] at hd
  rw [← hd]
  exact (map_ne_zero_iff s s.injective).mpr h

theorem projected_stable_of_conjugate_columns
    (P : Matrix ρ τ (MvPolynomial σ k)) (t : σ → K)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt P y) = finrank K (columnsAt P t)), columnsAt P y)
    (transport : ∀ (s : k ≃ₐ[ℚ] k) (y : σ → k),
      ∃ z : σ → k, ∀ i j, s (aeval z (P i j)) = aeval y (P i j))
    (proj : (ρ → k) →ₗ[k] (J → k))
    (rational : ∀ (s : k ≃ₐ[ℚ] k) v, proj (s ∘ v) = s ∘ proj v)
    (s : k ≃ₐ[ℚ] k) (v : J → k) (hv : v ∈ V.map proj) :
    s ∘ v ∈ V.map proj := by
  refine projected_intersection_stable P t V fixedSpace ?_ proj rational s v hv
  intro u y hy
  obtain ⟨z, hz⟩ := transport u y
  refine ⟨z, ?_, ?_⟩
  · have e := le_antisymm (rank_conjugate_le u (P.map (aeval z)) (P.map (aeval y)) hz)
      (rank_conjugate_le u.symm _ _ (fun i j => u.symm_apply_eq.mpr (hz i j).symm))
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at e
    exact e.trans hy
  · intro j
    apply Submodule.subset_span
    exact ⟨j, funext fun i => (hz i j).symm⟩

end Q484.Curve
