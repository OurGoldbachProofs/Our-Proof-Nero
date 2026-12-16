import Q484.Main.EvalNonzero
import Q484.Geometry.AffineEval

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry

theorem stollGenericValueEq {k L : Type} [Field k] [Field L] [Algebra k L]
    (X : Over (Spec (.of k))) [IsIntegral X.left]
    (p : Over.mk (fieldSpecMap k L) ⟶ X) (hp : p.left (⊥ : PrimeSpectrum L) = genericPoint X.left)
    (U V : X.left.Opens) [Nonempty U] [Nonempty V]
    (hu : p.left (⊥ : PrimeSpectrum L) ∈ U) (hv : p.left (⊥ : PrimeSpectrum L) ∈ V)
    (a : Γ(X.left,U)) (b : Γ(X.left,V))
    (h : X.left.germToFunctionField U a = X.left.germToFunctionField V b) :
    sectionValue U a p.left hu = sectionValue V b p.left hv := by
  have hw : p.left (⊥ : PrimeSpectrum L) ∈ U ⊓ V := ⟨hu,hv⟩
  letI : Nonempty (U ⊓ V : X.left.Opens) := ⟨⟨_,hw⟩⟩
  have hg : genericPoint X.left ∈ U ⊓ V := hp ▸ hw
  have left : U ⊓ V ≤ U := inf_le_left
  have right : U ⊓ V ≤ V := inf_le_right
  have eq : X.left.presheaf.map (homOfLE left).op a =
      X.left.presheaf.map (homOfLE right).op b := by
    apply X.left.germToFunctionField_injective (U ⊓ V)
    change X.left.presheaf.germ (U ⊓ V) (genericPoint X.left) hg
        (X.left.presheaf.map (homOfLE left).op a) =
      X.left.presheaf.germ (U ⊓ V) (genericPoint X.left) hg
        (X.left.presheaf.map (homOfLE right).op b)
    rw [X.left.presheaf.germ_res_apply,X.left.presheaf.germ_res_apply]
    exact h
  exact (Q484.Main.eval_restrict p.left left a hw).symm.trans
    ((congrArg (fun s => sectionValue (U ⊓ V) s p.left hw) eq).trans
      (Q484.Main.eval_restrict p.left right b hw))

end Q484.Curve
