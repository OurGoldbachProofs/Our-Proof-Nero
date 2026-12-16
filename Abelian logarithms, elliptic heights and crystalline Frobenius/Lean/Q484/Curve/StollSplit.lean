import Q484.Rank.ComplementMultiple
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
variable {k : Type} [Field k]

theorem stoll_split (R B : AbelianVariety k) (u : R.variety ⟶ B.variety)
    (s : B.variety ⟶ R.variety) [IsMonHom u] [IsMonHom s] (t : ℕ)
    (e : s ≫ u = B.multiplication (t : ℤ)) :
    ∃ (d : R.variety ⟶ R.variety) (_ : IsMonHom d), d ≫ u = 1 ∧
      ∀ z, mapPoints R R d z + mapPoints B R s (mapPoints R B u z) = t • z := by
  have hm : IsMonHom (R.multiplication (t : ℤ)) := by
    apply isMonHom_of_additive
    intro T x y
    rw [R.multiplication_apply, R.multiplication_apply, R.multiplication_apply, smul_add]
    rfl
  let d := R.multiplication (t : ℤ) * (u ≫ s)⁻¹
  have md : IsMonHom d := by
    unfold d
    rw [CategoryTheory.Hom.mul_def]
    infer_instance
  refine ⟨d,md,?_,?_⟩
  · let q : schemePoints R.variety R.variety →+ schemePoints B.variety R.variety :=
      { toFun := fun x => Additive.ofMul (x.toMul ≫ u)
        map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := R.variety) u)
        map_add' := fun x y => congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul u) }
    have h : R.multiplication (t : ℤ) ≫ u = u ≫ B.multiplication (t : ℤ) := by
      have h' := congrArg Additive.toMul (map_zsmul q (t : ℤ) (Additive.ofMul (𝟙 R.variety)))
      change R.multiplication (t : ℤ) ≫ u = (Additive.ofMul u).toMul ≫ B.multiplication (t : ℤ)
      rw [B.multiplication_apply]
      have hq : q (Additive.ofMul (𝟙 R.variety)) = Additive.ofMul u :=
        congrArg Additive.ofMul (Category.id_comp u)
      rw [hq] at h'
      rw [← Category.id_comp (R.multiplication (t : ℤ))]
      change ((Additive.ofMul (𝟙 R.variety)).toMul ≫ R.multiplication (t : ℤ)) ≫ u = _
      rw [R.multiplication_apply]
      exact h'
    have hd : d * (u ≫ s) = R.multiplication (t : ℤ) := by simp [d]
    have he := congrArg (fun f => f ≫ u) hd
    change (d * (u ≫ s)) ≫ u = R.multiplication (t : ℤ) ≫ u at he
    rw [MonObj.mul_comp,Category.assoc,e,h] at he
    exact mul_right_cancel (he.trans (one_mul _).symm)
  · intro z
    apply Additive.toMul.injective
    change (z.toMul ≫ d) * ((z.toMul ≫ u) ≫ s) = (t • z).toMul
    rw [Category.assoc,← MonObj.comp_mul,show d * (u ≫ s) = R.multiplication (t : ℤ) by simp [d],
      R.multiplication_apply, natCast_zsmul]
end Q484.Curve


