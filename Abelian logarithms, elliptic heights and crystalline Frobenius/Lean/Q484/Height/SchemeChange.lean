import Q484.Height.SchemeFibre
import Q484.Height.FibreChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Height
noncomputable section

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [LinearOrder I] [Fintype I]
  {B G : Over (Spec (.of K))} {H : PairIndex I → Over (Spec (.of K))}
  (π : ∀ j, H j ⟶ B)

variable (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
  (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow π))
  [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (π j)]
  [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]

local notation "X" => Over.mk (fieldSpecMap K L)

variable {A : Type} [AddCommGroup A] (b : schemePoints B X ≃+ A)

def schemeChange (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow π))
    (b : schemePoints B X ≃+ A) : schemePoints G X ≃+
    fibreGroup (fun j => b.toAddMonoidHom.comp (mapFieldPoints (L := L) (π j))) :=
  (schemeFibreEquiv (L := L) π u v sq).trans
    (fibreChange b (fun j => mapFieldPoints (L := L) (π j)))

end
end Q484.Height

