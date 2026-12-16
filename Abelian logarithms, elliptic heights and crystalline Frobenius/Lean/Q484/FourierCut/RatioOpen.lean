import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart

namespace Q484.FourierCut

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {I K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ space I K)
    (m : I) (hm : ⊤ ≤ f ⁻¹ᵁ U K m) (i : I)

theorem ratio_open :
    X.basicOpen (f.appLE (U K m) ⊤ hm (sectionEquiv K m (ratio K m i))) ≤
      f ⁻¹ᵁ U K i := by
  have aux (V : X.Opens) (hV : V = f ⁻¹ᵁ U K m) :
      X.basicOpen (f.appLE (U K m) V hV.le (sectionEquiv K m (ratio K m i))) ≤
        f ⁻¹ᵁ U K i := by
    subst V
    rw [Scheme.Hom.appLE_eq_app, ← Scheme.preimage_basicOpen, ratio_basicOpen]
    exact fun _ hx => hx.2
  exact aux ⊤ (le_antisymm hm le_top)

theorem ratio_value (x : Spec (.of ℂ) ⟶ X) :
    sectionValue ⊤ (f.appLE (U K m) ⊤ hm (sectionEquiv K m (ratio K m i))) x
      (by trivial) =
    Q484.Main.affineCoord (x ≫ f) m
      (hm (show x (⊥ : PrimeSpectrum ℂ) ∈ (⊤ : X.Opens) from trivial)) i := by
  unfold Q484.Main.affineCoord sectionValue
  exact congrArg (fun g : Γ(space I K, U K m) ⟶ Γ(Spec (.of ℂ), ⊤) =>
    (Scheme.ΓSpecIso (.of ℂ)).hom (g (sectionEquiv K m (ratio K m i))))
    (Scheme.Hom.appLE_comp_appLE x f (U K m) ⊤ ⊤ hm le_rfl)

end Q484.FourierCut
