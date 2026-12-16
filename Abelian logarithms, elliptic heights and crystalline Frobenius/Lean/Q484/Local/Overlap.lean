import Q484.Local.ChartRestriction

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

attribute [local instance] chartAlgebra

universe u
variable {K : Type u} [NormedField K] {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {X Y : Over (Spec (.of K))} {e : fieldSource K ⟶ X} {d : fieldSource K ⟶ Y}

theorem affine_chart_finiteType [LocallyOfFiniteType X.hom]
    (C : RegularChart X e ρ) (hc : IsAffineOpen C.U) :
    Algebra.FiniteType K Γ(X.left, C.U) := by
  have hf := X.hom.finiteType_appLE (isAffineOpen_top _) hc (by simp)
  have hi : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType := by
    apply RingHom.FiniteType.of_surjective
    intro a
    refine ⟨(Scheme.ΓSpecIso (.of K)).hom a, ?_⟩
    exact congrArg (fun g : Γ(Spec (.of K), ⊤) ⟶ Γ(Spec (.of K), ⊤) => g a)
      (Scheme.ΓSpecIso (.of K)).hom_inv_id
  exact hf.comp hi

/-- The source and target opens need not themselves be affine. The smaller
chart contains x and carries a finite family of algebra generators. -/
theorem affine_overlap [LocallyOfFiniteType X.hom]
    (C : RegularChart X e ρ) (D : RegularChart Y d σ) (f : X ⟶ Y)
    (x : fieldSource K ⟶ X) (hx : pointSupport X x ∈ C.U)
    (hy : pointSupport Y (x ≫ f) ∈ D.U) :
    ∃ (ι : Type u) (_ : Fintype ι) (V : RegularChart X x ι),
      IsAffineOpen V.U ∧ V.U ≤ C.U ∧ V.U ≤ f.left ⁻¹ᵁ D.U ∧
      ∀ a : Γ(X.left, V.U), ∃ P : MvPolynomial ι K, MvPolynomial.aeval V.coord P = a := by
  have hm : pointSupport X x ∈ C.U ⊓ f.left ⁻¹ᵁ D.U := ⟨hx, hy⟩
  obtain ⟨U, ha, hu, hs⟩ := exists_isAffineOpen_mem_and_subset hm
  have hle : U ≤ C.U ⊓ f.left ⁻¹ᵁ D.U := hs
  let E : RegularChart X x Empty := ⟨U, hu, Empty.elim⟩
  letI : Algebra K Γ(X.left, E.U) := chartAlgebra E
  obtain ⟨s, hgen⟩ := affine_chart_finiteType E ha
  let V : RegularChart X x {a // a ∈ s} := ⟨U, hu, Subtype.val⟩
  refine ⟨_, inferInstance, V, ha, hle.trans inf_le_left, hle.trans inf_le_right, ?_⟩
  have hsur : Function.Surjective (MvPolynomial.aeval (R := K)
      (Subtype.val : {a // a ∈ s} → Γ(X.left, E.U))) := by
    intro a
    rw [← Set.mem_range, ← AlgHom.coe_range, ← Algebra.adjoin_eq_range, SetLike.mem_coe, hgen]
    apply Algebra.mem_top
  exact hsur

variable (C : RegularChart X e ρ) (D : RegularChart Y d σ) (f : X ⟶ Y)
    {x : fieldSource K ⟶ X} {ι : Type*} [Fintype ι] (V : RegularChart X x ι)

noncomputable def overlapSource (h : V.U ≤ C.U) :
    Γ(X.left, C.U) →ₐ[K] Γ(X.left, V.U) :=
  chartRestriction V C (𝟙 X) (by simpa using h)

noncomputable def overlapTarget (h : V.U ≤ f.left ⁻¹ᵁ D.U) :
    Γ(Y.left, D.U) →ₐ[K] Γ(X.left, V.U) :=
  chartRestriction V D f h

end Q484.Local
