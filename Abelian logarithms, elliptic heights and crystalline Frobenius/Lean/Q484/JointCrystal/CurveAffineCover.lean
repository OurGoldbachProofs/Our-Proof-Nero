import Q484.JointCrystal.CurveGraphPlaces

open CategoryTheory AlgebraicGeometry NumberField
namespace Q484.JointCrystal
open Q484.Geometry Q484.Local

def CurveAffineCover {K I J : Type} [Field K] [NumberField K]
    (A : AbelianVariety K)
    (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    (f : ∀ i, Over.mk (chartBase K (B i)) ⟶ A.variety) (x : ∀ i, J → B i) : Prop :=
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v],
          ∀ y : Over.mk (fieldSpecMap K F) ⟶ A.variety,
            ∃ (i : I) (φ : B i →ₐ[K] F), chartPull φ ≫ f i = y ∧
              ∀ j, ∃ z, curveFrameInclusion w z = φ (x i j)

end Q484.JointCrystal
