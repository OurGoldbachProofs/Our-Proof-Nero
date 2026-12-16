import Q484.Rank.PolarDescent
import Q484.Rank.PolarKernel
import Q484.Rank.PolarProduct

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false in
theorem polar_realization {K X : Type} [Field K] [IsAlgClosed K] [AddCommGroup X]
    (B C D : AbelianVariety K) (b : B.points ≃+ X) (H : AddSubgroup X)
    (c : C.points ≃+ H) (i : C.variety ⟶ B.variety) [IsMonHom i]
    (hi : ∀ x, b (mapPoints C B i x) = H.subtype (c x))
    (φ : B.variety ⟶ D.variety) [IsMonHom φ]
    [IsFinite (i ≫ φ).left] [Surjective (i ≫ φ).left] [Etale (i ≫ φ).left] :
    ∃ ψ : X →+ D.points,
      Function.Surjective (ψ.comp H.subtype) ∧ Finite (ψ.comp H.subtype).ker ∧
      ∀ n : ℕ, ∀ u : D.points →+ H, (∀ a : H, u (ψ a) = n • a) →
      ∃ f : B.variety ⟶ B.variety, ∀ x : B.points,
        H.subtype (u (ψ (b x))) = b (Additive.ofMul (x.toMul ≫ f)) := by
  let ψ := (mapPoints B D φ).comp b.symm.toAddMonoidHom
  have hψ (x : C.points) : ψ (c x) = mapPoints C D (i ≫ φ) x := by
    change ψ (H.subtype (c x)) = _
    rw [← hi]
    change mapPoints B D φ (b.symm (b _)) = _
    rw [AddEquiv.symm_apply_apply]
    exact congrArg Additive.ofMul (Category.assoc x.toMul i φ)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := mapPoints_surjective C D (i ≫ φ) y
    exact ⟨c x, (hψ x).trans hx⟩
  · letI := mapPoints_finite_ker C D (i ≫ φ)
    let l : (ψ.comp H.subtype).ker → (mapPoints C D (i ≫ φ)).ker := fun x =>
      ⟨c.symm x.val, by
        rw [AddMonoidHom.mem_ker, ← hψ, AddEquiv.apply_symm_apply]
        exact x.property⟩
    exact Finite.of_injective l (fun x y h => Subtype.ext (c.symm.injective
      (congrArg Subtype.val h)))
  · intro n u hu
    letI := polar_product_reduced C D (i ≫ φ)
    obtain ⟨g, _, hg⟩ := polar_descent C D (i ≫ φ) n (c.symm.toAddMonoidHom.comp u)
      (fun x => by
        change c.symm (u (mapPoints C D (i ≫ φ) x)) = n • x
        rw [← hψ, hu, map_nsmul, AddEquiv.symm_apply_apply])
    refine ⟨φ ≫ g ≫ i, fun x => ?_⟩
    have he : ψ (b x) = mapPoints B D φ x := by
      change mapPoints B D φ (b.symm (b x)) = _
      rw [AddEquiv.symm_apply_apply]
    rw [he, ← AddEquiv.apply_symm_apply c (u _), ← hi]
    have hy : c.symm (u (mapPoints B D φ x)) =
        Additive.ofMul ((x.toMul ≫ φ) ≫ g) := (hg _).symm
    rw [hy]
    change b (Additive.ofMul (((x.toMul ≫ φ) ≫ g) ≫ i)) = _
    simp only [Category.assoc]

end Q484.Rank
