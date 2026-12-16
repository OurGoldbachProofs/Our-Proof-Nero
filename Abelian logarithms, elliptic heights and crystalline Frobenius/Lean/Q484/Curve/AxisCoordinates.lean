import Q484.Curve.AxisCM

namespace Q484.Curve
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

theorem axisCoordinates {K P : Type} [Field K] [AddCommGroup P]
    {E A : Over (Spec (.of K))} [GrpObj E] [IsCommMonObj E]
    [GrpObj A] [IsCommMonObj A]
    (s : schemePoints A (fieldSource K) ≃+ geometricTrace P)
    (t : schemePoints E (fieldSource K) ≃+ P)
    (π : Fin 5 → (A ⟶ E)) (u : Fin 5 → (E ⟶ A))
    (proj : ∀ i (x : schemePoints A (fieldSource K)),
      t (Additive.ofMul (x.toMul ≫ π i)) = (s x).val i)
    (comp : ∀ j i, u j ≫ π i =
      (if j = i then 𝟙 E else 1) * (if (0 : Fin 5) = i then 𝟙 E else 1)⁻¹)
    (j : Fin 5) (x : schemePoints E (fieldSource K)) :
    s (Additive.ofMul (x.toMul ≫ u j)) = tracePair j 0 (t x) := by
  apply Subtype.ext
  funext i
  rw [← proj,tracePair_apply]
  change t (Additive.ofMul ((x.toMul ≫ u j) ≫ π i)) = _
  rw [Category.assoc,comp,MonObj.comp_mul,GrpObj.comp_inv]
  have h (k : Fin 5) :
      t (Additive.ofMul (x.toMul ≫ (if k = i then 𝟙 E else 1))) =
        if k = i then t x else 0 := by
    split
    · rw [Category.comp_id]; rfl
    · rw [MonObj.comp_one]; exact map_zero t
  rw [← h,← h]
  exact map_sub t _ _

end Q484.Curve
