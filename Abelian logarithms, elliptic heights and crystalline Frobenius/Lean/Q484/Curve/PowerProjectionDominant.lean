import Q484.Curve.SumDominantScheme

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} {g : ℕ}

theorem powerProjectionDominant (π : Fin g → (Y ⟶ X))
    (hp : IsLimit (Fan.mk (f := fun _ : Fin g => X) Y π)) (i : Fin g) :
    IsDominant (π i).left := by
  let d : X ⟶ Y := Fan.IsLimit.lift hp (fun _ => 𝟙 X)
  have hd : d ≫ π i = 𝟙 X := Fan.IsLimit.fac hp (fun _ => 𝟙 X) i
  have he : d.left ≫ (π i).left = 𝟙 X.left :=
    congrArg (fun t : X ⟶ X => t.left) hd
  have hs : Function.Surjective (π i).left := by
    intro x
    exact ⟨d.left x,congrArg (fun t : X.left ⟶ X.left => t x) he⟩
  exact ⟨hs.denseRange⟩

end Q484.Curve
