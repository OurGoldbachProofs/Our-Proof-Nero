import Q484.Curve.AlgebraicPart

namespace Q484.Curve
open Module MvPolynomial

variable {k K σ ρ ι : Type*} [Field k] [Infinite k] [Field K] [Algebra k K]
  [Fintype ρ] [Fintype ι]

/-- §12.1. The tangent fibre over a parameter is a coset of the
vertical tangent space. Only maximal-rank parameters need lifts. -/
theorem vertical_algebraic (M : Matrix ρ ι (MvPolynomial σ k))
    {x : σ → K} (hx : AlgebraicIndependent k x)
    (U : Submodule k (ρ → k))
    (lift : ∀ y : σ → k, finrank k (columnsAt M y) = finrank K (columnsAt M x) →
      ∃ z : ρ → k, ∀ w ∈ U,
        finrank k (columnsAt M y ⊔ Submodule.span k {z + w} : Submodule k (ρ → k)) ≤
          finrank K (columnsAt M x)) :
    ∀ w ∈ U, (fun i => algebraMap k K (w i)) ∈ columnsAt M x := by
  let I := { y : σ → k // finrank k (columnsAt M y) = finrank K (columnsAt M x) }
  choose z hz using (fun i : I => lift i.val i.property)
  have h : U ≤ ⨅ i : I, columnsAt M i.val := by
    apply vertical_le_fixed (fun i : I => columnsAt M i.val) U
      (fun i => {v | ∃ u ∈ U, z i + u = v})
    · intro i
      exact ⟨_, 0, U.zero_mem, rfl⟩
    · rintro i _ ⟨u, hu, rfl⟩ w hw
      exact ⟨u + w, U.add_mem hu hw, (add_assoc _ _ _).symm⟩
    · rintro i _ ⟨u, hu, rfl⟩
      exact (hz i u hu).trans i.property.ge
  intro w hw
  apply (algebraic_part_test M hx w).mpr
  intro y hy
  exact (iInf_le (fun i : I => columnsAt M i.val) (⟨y, hy⟩ : I)) (h hw)

omit [Infinite k] [Fintype ρ] [Fintype ι] in
theorem projection_fibre_bound (M : Matrix ρ ι (MvPolynomial σ k))
    (x : σ → K) (T : Submodule k ((σ → k) × (ρ → k))) (U : Submodule k (ρ → k))
    (onto : ∀ y, ∃ z, (y, z) ∈ T)
    (vertical : ∀ w ∈ U, ((0 : σ → k), w) ∈ T)
    (bound : ∀ y z, (y, z) ∈ T →
      finrank k (columnsAt M y ⊔ Submodule.span k {z} : Submodule k (ρ → k)) ≤
        finrank K (columnsAt M x)) :
    ∀ y : σ → k, finrank k (columnsAt M y) = finrank K (columnsAt M x) →
      ∃ z : ρ → k, ∀ w ∈ U,
        finrank k (columnsAt M y ⊔ Submodule.span k {z + w} : Submodule k (ρ → k)) ≤
          finrank K (columnsAt M x) := by
  intro y _
  obtain ⟨z, hz⟩ := onto y
  refine ⟨z, fun w hw => bound y (z + w) ?_⟩
  have h := T.add_mem hz (vertical w hw)
  change (y + 0, z + w) ∈ T at h
  rwa [add_zero] at h

/-- In rational point spaces the projected cyclic closure is a subspace
of B × W. The isogeny gives injectivity of the first projection there,
and the inverse graph is represented by a rational homomorphism in D. -/
theorem vertical_evaluation_bound {B W : Type*} [AddCommGroup B] [Module ℚ B]
    [AddCommGroup W] [Module ℚ W]
    (M : Matrix ρ ι (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (D : Submodule ℚ (B →ₗ[ℚ] W)) [FiniteDimensional ℚ D]
    (P : B) (S : Set W) (U : W → Submodule k (ρ → k))
    (G : W → Submodule ℚ (B × W))
    (lift : ∀ Y ∈ S, ∀ y : σ → k, finrank k (columnsAt M y) = finrank K (columnsAt M x) →
      ∃ z : ρ → k, ∀ w ∈ U Y,
        finrank k (columnsAt M y ⊔ Submodule.span k {z + w} : Submodule k (ρ → k)) ≤
          finrank K (columnsAt M x))
    (multiple : ∀ Y ∈ S, ∃ c : ℚ, c ≠ 0 ∧ (c • P, c • Y) ∈ G Y)
    (isogeny : ∀ Y ∈ S, (∀ w ∈ U Y, (fun i => algebraMap k K (w i)) ∈ columnsAt M x) →
      (∀ v : W, ((0 : B), v) ∈ G Y → v = 0) ∧
      ∃ f : D, ∀ b : B, (b, f.val b) ∈ G Y) :
    FiniteDimensional ℚ (Submodule.span ℚ S) ∧
    finrank ℚ (Submodule.span ℚ S) ≤ finrank ℚ D := by
  let ev : D →ₗ[ℚ] W :=
    { toFun := fun f => f.val P
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply evaluation_rank_bound ev S
  intro Y hY
  obtain ⟨inj, f, hf⟩ := isogeny Y hY (vertical_algebraic M hx (U Y) (lift Y hY))
  obtain ⟨c, hc, hm⟩ := multiple Y hY
  have hg := (G Y).sub_mem (hf (c • P)) hm
  change (c • P - c • P, f.val (c • P) - c • Y) ∈ G Y at hg
  rw [sub_self, map_smul] at hg
  exact ⟨c, hc, c • f, sub_eq_zero.mp (inj _ hg)⟩

end Q484.Curve
