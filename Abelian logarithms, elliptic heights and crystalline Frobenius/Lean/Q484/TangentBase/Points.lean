import Q484.Spread.ChartDual
import Q484.Local.TangentGerm
import Q484.TangentBase.Stalk

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local

namespace Q484.TangentBase
noncomputable section
universe u

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (e : fieldSource K ⟶ A)

/-- Dual-number points over the base field that reduce to the given point. -/
abbrev DualPoint := {δ : Spec (.of (DualNumber K)) ⟶ A.left //
  dualZeroSection K ≫ δ = e.left ∧
  δ ≫ A.hom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K))}

def tangentEquiv : lieSpace A e ≃ DualPoint A e :=
  Equiv.ofBijective (fun v : lieSpace A e =>
    (⟨tangentPoint v, tangentPoint_zero v, tangentPoint_base v⟩ : DualPoint A e)) (by
      constructor
      · intro v w h
        exact Q484.Spread.tangentPoint_injective (congrArg Subtype.val h)
      · intro δ
        obtain ⟨v, hv⟩ := Q484.Spread.tangentPoint_exists (e := e) δ.val δ.property.1 δ.property.2
        exact ⟨v, Subtype.ext hv⟩)

variable {A e}

theorem tangentEquiv_val (v : lieSpace A e) :
    (tangentEquiv A e v).val = tangentPoint v := rfl

theorem tangentEquiv_symm_val (δ : DualPoint A e) :
    tangentPoint ((tangentEquiv A e).symm δ) = δ.val :=
  congrArg Subtype.val ((tangentEquiv A e).apply_symm_apply δ)

theorem tangentEquiv_symm_section (δ : DualPoint A e) (U : A.left.Opens)
    (hU : IsAffineOpen U) (he : pointSupport A e ∈ U)
    (ht : ⊤ ≤ δ.val ⁻¹ᵁ U) (f : Γ(A.left,U)) :
    ((Scheme.ΓSpecIso (.of (DualNumber K))).hom (δ.val.appLE U ⊤ ht f)).snd =
      Lie.eval A e ((tangentEquiv A e).symm δ)
        (A.left.presheaf.germ U (pointSupport A e) he f) := by
  obtain ⟨v, rfl⟩ := (tangentEquiv A e).surjective δ
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun z : DualNumber K => z.snd) (tangentPoint_section v U hU he ht f)

theorem tangentEquiv_symm_germ (δ : DualPoint A e)
    (h : δ.val (IsLocalRing.closedPoint (DualNumber K)) = pointSupport A e)
    (a : Lie.localRing A e) :
    (ringMap δ.val h a).snd = Lie.eval A e ((tangentEquiv A e).symm δ) a := by
  have heq := stalkMap_injective (ringMap δ.val h)
    (lieDualPoint ((tangentEquiv A e).symm δ))
    ((ringMap_spec δ.val h).trans (tangentEquiv_symm_val δ).symm)
  rw [heq]
  rfl

end
end Q484.TangentBase
