import Q484.Geometry.AdaptedParameters

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.VectorExtension

variable {K : Type} [Field K] {A : AbelianVariety K}

theorem kernel_constant (F : VectorExtension A) (g : A.variety ⟶ F.total)
    (hg : g ≫ F.projection = 1) (h0 : A.origin ≫ g = 1)
    (hc : ∀ x : Γ(A.variety.left, ⊤), ∃ k : K, x = baseConstant A.variety k) :
    g = 1 := by
  obtain ⟨v, hv⟩ := (F.exactness A.variety (Additive.ofMul g)).mp
    (congrArg Additive.ofMul hg)
  have hz : (fun i => A.origin.left.appTop (v i)) = (0 : Fin F.degree →
      Γ((fieldSource K).left, ⊤)) := by
    apply F.faithful (fieldSource K)
    rw [← F.natural A.origin v, hv, map_zero]
    exact congrArg Additive.ofMul h0
  have hv0 : v = 0 := by
    funext i
    obtain ⟨k, hk⟩ := hc (v i)
    have hi : A.origin.left.appTop (v i) = 0 := congrFun hz i
    have he := sectionValue_baseConstant A.variety A.origin k
    rw [← hk] at he
    unfold sectionValue at he
    have happ : A.origin.left.appLE ⊤ ⊤
        (show ⊤ ≤ A.origin.left ⁻¹ᵁ ⊤ from le_rfl) = A.origin.left.appTop :=
      Scheme.Hom.appLE_eq_app A.origin.left (U := ⊤)
    rw [happ, hi, map_zero] at he
    rw [hk, ← he]
    simp [baseConstant]
  rw [hv0, map_zero] at hv
  exact congrArg Additive.toMul hv.symm

end Q484.Geometry.VectorExtension
