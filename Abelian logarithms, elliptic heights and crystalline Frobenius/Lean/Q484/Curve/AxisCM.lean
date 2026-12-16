import Q484.Curve.IntegralCM
import Q484.Geometry.Abelian

namespace Q484.Curve
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- The entries on the difference axes are elliptic endomorphisms. -/
theorem axisCM {Ω P : Type} [Field Ω] [AddCommGroup P]
    {E0 A0 : Over (Spec (.of Ω))} [GrpObj E0] [IsCommMonObj E0]
    [GrpObj A0] [IsCommMonObj A0]
    (split : schemePoints A0 (fieldSource Ω) ≃+ geometricTrace P)
    (t : schemePoints E0 (fieldSource Ω) ≃+ P) (I : P →+ P)
    (π : Fin 5 → (A0 ⟶ E0)) (u : Fin 5 → (E0 ⟶ A0))
    (hπ : ∀ i, IsMonHom (π i)) (hu : ∀ j, IsMonHom (u j))
    (proj : ∀ i (x : schemePoints A0 (fieldSource Ω)),
      t (Additive.ofMul (x.toMul ≫ π i)) = (split x).val i)
    (axis : ∀ j (x : schemePoints E0 (fieldSource Ω)),
      split (Additive.ofMul (x.toMul ≫ u j)) = tracePair j 0 (t x))
    (cm : ∀ g : E0 ⟶ E0, IsMonHom g → ∃ a b : ℤ,
      ∀ x : schemePoints E0 (fieldSource Ω),
        t (Additive.ofMul (x.toMul ≫ g)) = a • t x + b • I (t x))
    (f : A0 ⟶ A0) (hf : IsMonHom f) (i j : Fin 5) :
    ∃ a b : ℤ, ∀ x : P,
      (split (Additive.ofMul ((split.symm (tracePair j 0 x)).toMul ≫ f))).val i =
        a • x + b • I x := by
  have := hπ i
  have haxis := hu j
  obtain ⟨a, b, h⟩ := cm (u j ≫ f ≫ π i) (by infer_instance)
  refine ⟨a, b, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := t.surjective x
  rw [← axis j y, split.symm_apply_apply, ← proj i]
  change t (Additive.ofMul (((y.toMul ≫ u j) ≫ f) ≫ π i)) = _
  rw [Category.assoc, Category.assoc]
  exact h y

end Q484.Curve
