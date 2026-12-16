import Q484.Mixed.SchemeTorus
import Q484.Mixed.Points

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry
noncomputable section

variable {K : Type} [Field K] (A : AbelianVariety K) (T : Type)

/-- A K-endomorphism of the direct product, described by the four
restrictions obtained by composing inclusions and projections. The
homomorphism laws are evaluated over every field extension. -/
structure BlockEnd where
  aa : A.variety ⟶ A.variety
  ta : schemeTorus K T ⟶ A.variety
  atorus : A.variety ⟶ schemeTorus K T
  tt : schemeTorus K T ⟶ schemeTorus K T
  aaMap : ∀ (L : Type) [Field L] [Algebra K L], A.pointsOver L →+ A.pointsOver L
  taMap : ∀ (L : Type) [Field L] [Algebra K L], Additive (T → Lˣ) →+ A.pointsOver L
  atMap : ∀ (L : Type) [Field L] [Algebra K L], A.pointsOver L →+ Additive (T → Lˣ)
  ttMap : ∀ (L : Type) [Field L] [Algebra K L], (T → Lˣ) →* (T → Lˣ)
  haa : ∀ (L : Type) [Field L] [Algebra K L] (x : A.pointsOver L),
    (aaMap L x).toMul = x.toMul ≫ aa
  hta : ∀ (L : Type) [Field L] [Algebra K L] (x : Additive (T → Lˣ)),
    (taMap L x).toMul = schemeTorusPoints K L T x.toMul ≫ ta
  hat : ∀ (L : Type) [Field L] [Algebra K L] (x : A.pointsOver L),
    x.toMul ≫ atorus = schemeTorusPoints K L T (atMap L x).toMul
  htt : ∀ (L : Type) [Field L] [Algebra K L] (x : T → Lˣ),
    schemeTorusPoints K L T x ≫ tt = schemeTorusPoints K L T (ttMap L x)

variable {A T}

def BlockEnd.eval (f : BlockEnd A T) {L : Type} [Field L] [Algebra K L]
    (x : productPoints A T L) : productPoints A T L :=
  (f.aaMap L x.1 + f.taMap L x.2, f.atMap L x.1 + Additive.ofMul (f.ttMap L x.2.toMul))

theorem constant_zero_comp {X Y : Over (Spec (.of K))} (f : X ⟶ Y) :
    f ≫ (0 : schemePoints A.variety Y).toMul = (0 : schemePoints A.variety X).toMul :=
  MonObj.comp_one (M := A.variety) f

end
end Q484.Mixed
