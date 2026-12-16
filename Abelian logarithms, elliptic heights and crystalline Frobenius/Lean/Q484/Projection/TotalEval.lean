import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {X Y : Over (Spec (.of K))} (f : X ⟶ Y) (V : Y.left.Opens)

theorem totalEval_restrict {W : Y.left.Opens} (hw : W ≤ V)
    (h : Over.mk (fieldSpecMap K L) ⟶ X)
    (hh : h.left (⊥ : PrimeSpectrum L) ∈ f.left ⁻¹ᵁ W) (r : Γ(Y.left, V)) :
    ambientEval (f.left ⁻¹ᵁ W) h hh
      (f.left.app W (Y.left.presheaf.map (homOfLE hw).op r)) =
    ambientEval V (h ≫ f) (hw hh) r := by
  have he : ⊤ ≤ h.left ⁻¹ᵁ (f.left ⁻¹ᵁ W) := by
    intro z _
    change h.left z ∈ f.left ⁻¹ᵁ W
    rw [show z = (⊥ : PrimeSpectrum L) from Subsingleton.elim (α := PrimeSpectrum L) _ _]
    exact hh
  have hc := Scheme.Hom.appLE_comp_appLE h.left f.left W (f.left ⁻¹ᵁ W) ⊤ le_rfl he
  rw [Scheme.Hom.appLE_eq_app] at hc
  have hr := (h.left ≫ f.left).map_appLE (show ⊤ ≤ (h.left ≫ f.left) ⁻¹ᵁ W from he)
    (homOfLE hw).op
  refine Eq.trans ?_ (congrArg (fun g : Γ(Y.left, V) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (g r)) hr)
  exact congrArg (fun g : Γ(Y.left, W) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (g (Y.left.presheaf.map (homOfLE hw).op r))) hc

theorem totalEval (δ : Γ(Y.left, V)) (h : Over.mk (fieldSpecMap K L) ⟶ X)
    (hh : h.left (⊥ : PrimeSpectrum L) ∈ f.left ⁻¹ᵁ Y.left.basicOpen δ)
    (r : Γ(Y.left, V)) :
    ambientEval (f.left ⁻¹ᵁ Y.left.basicOpen δ) h hh
      (f.left.app (Y.left.basicOpen δ)
        (Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le δ)).op r)) =
    ambientEval V (h ≫ f) ((Y.left.basicOpen_le δ) hh) r :=
  totalEval_restrict f V (Y.left.basicOpen_le δ) h hh r

end Q484.Projection
