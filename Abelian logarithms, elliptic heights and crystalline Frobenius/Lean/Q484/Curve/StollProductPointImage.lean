import Q484.Curve.StollProductSelector

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem stollProductPointImage {F I : Type} [Field F] [IsAlgClosed F]
    (e : I → ℕ) (A₀ : AbelianVariety F) (Afac : I → AbelianVariety F)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (Afac i).variety))
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (Afac j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Afac j.1).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (S : I → Prop) [DecidablePred S]
    (r : A₀.variety ⟶ A₀.variety) [IsMonHom r] (t : ℤ) (ht : 0 < t)
    (hr : ∀ i b, r ≫ π i b = if S i then A₀.multiplication t ≫ π i b else 1)
    (ff : A₀.MilneFiniteFlat) (y : ProdA.points) :
    (∀ i b, ¬ S i → mapPoints ProdA (Afac i) (proj ⟨i,b⟩) y = 0) ↔
      ∃ x : A₀.points, mapPoints A₀ ProdA φ (mapPoints A₀ A₀ r x) = y := by
  have zero (x : A₀.points) (i : I) (b : Fin (e i)) (h : ¬ S i) :
      mapPoints ProdA (Afac i) (proj ⟨i,b⟩) (mapPoints A₀ ProdA φ (mapPoints A₀ A₀ r x)) = 0 := by
    apply Additive.toMul.injective
    change ((x.toMul ≫ r) ≫ φ) ≫ proj ⟨i,b⟩ = 1
    rw [Category.assoc,fac,Category.assoc,hr,if_neg h,MonObj.comp_one]
  constructor
  · intro hy
    obtain ⟨z,rfl⟩ := quotient_points_surjective A₀ ProdA φ y
    obtain ⟨hf,hflat⟩ := ff t.toNat (by omega)
    have := A₀.finite_flat_onto (A₀.multiplication t.toNat).left
    obtain ⟨x,hx⟩ := A₀.multiplication_surjective t.toNat z
    have hz : x.toMul ≫ A₀.multiplication t = z.toMul := by
      rw [A₀.multiplication_apply,← Int.toNat_of_nonneg ht.le,natCast_zsmul]
      exact congrArg Additive.toMul hx
    refine ⟨x,?_⟩
    apply Additive.toMul.injective
    apply Fan.IsLimit.hom_ext hprod
    rintro ⟨i,b⟩
    by_cases h : S i
    · change ((x.toMul ≫ r) ≫ φ) ≫ proj ⟨i,b⟩ = (z.toMul ≫ φ) ≫ proj ⟨i,b⟩
      rw [Category.assoc,Category.assoc z.toMul,fac,Category.assoc,hr,if_pos h,← Category.assoc,hz]
    · exact congrArg Additive.toMul ((zero x i b h).trans (hy i b h).symm)
  · rintro ⟨x,rfl⟩
    exact zero x

end Q484.Curve
