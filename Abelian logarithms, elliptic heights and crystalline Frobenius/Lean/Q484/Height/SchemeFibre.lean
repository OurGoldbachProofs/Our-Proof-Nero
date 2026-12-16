import Q484.Height.FibreGalois
import Q484.Geometry.Galois

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Height
noncomputable section

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [LinearOrder I] [Fintype I]
  {B G : Over (Spec (.of K))} {H : PairIndex I → Over (Spec (.of K))}
  (π : ∀ j, H j ⟶ B)

def fibreBaseArrow (I : Type) [LinearOrder I] [Fintype I] (B : Over (Spec (.of K))) :
    (∏ᶜ fun _ : I => B) ⟶ (∏ᶜ fun _ : PairIndex I => B) :=
  Pi.lift fun j => Pi.π (fun _ : I => B) j.val.1

def fibreTupleArrow : (∏ᶜ H) ⟶ (∏ᶜ fun _ : PairIndex I => B) :=
  Pi.lift fun j => Pi.π H j ≫ π j

variable (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
  (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow π))
  [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (π j)]
  [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]

local notation "X" => Over.mk (fieldSpecMap K L)

def schemeFibreMap : schemePoints G X →+
    fibreGroup (fun j => mapFieldPoints (L := L) (π j)) where
  toFun y := ⟨(fun k => mapFieldPoints (u ≫ Pi.π (fun _ : I => B) k) y,
      fun j => mapFieldPoints (v ≫ Pi.π H j) y),by
    intro j
    apply Additive.toMul.injective
    have h := congrArg (fun w => y.toMul ≫ w ≫ Pi.π (fun _ : PairIndex I => B) j) sq.w
    change (y.toMul ≫ v ≫ Pi.π H j) ≫ π j = y.toMul ≫ u ≫ Pi.π (fun _ : I => B) j.val.1
    simpa only [fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π]
      using h.symm⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext <;> funext j <;> exact map_zero (mapFieldPoints _)
  map_add' y z := by
    apply Subtype.ext
    apply Prod.ext <;> funext j <;> exact map_add (mapFieldPoints _) y z

theorem schemeFibre_bijective :
    Function.Bijective (schemeFibreMap (L := L) π u v sq) := by
  constructor
  · intro a b h
    apply Additive.toMul.injective
    apply sq.hom_ext
    · apply Pi.hom_ext
      intro k
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun x => (x.val.1 k).toMul) h
    · apply Pi.hom_ext
      intro j
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun x => (x.val.2 j).toMul) h
  · intro y
    let a := Pi.lift (fun k => (y.val.1 k).toMul)
    let b := Pi.lift (fun j => (y.val.2 j).toMul)
    have hw : a ≫ fibreBaseArrow I B = b ≫ fibreTupleArrow π := by
      apply Pi.hom_ext
      intro j
      simp only [a,b,fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π,
        Pi.lift_comp_π_assoc]
      exact congrArg Additive.toMul (y.property j).symm
    refine ⟨Additive.ofMul (sq.lift a b hw), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · funext k
      apply Additive.toMul.injective
      change sq.lift a b hw ≫ u ≫ Pi.π (fun _ : I => B) k = _
      rw [← Category.assoc,sq.lift_fst]
      exact Pi.lift_comp_π _ _
    · funext j
      apply Additive.toMul.injective
      change sq.lift a b hw ≫ v ≫ Pi.π H j = _
      rw [← Category.assoc,sq.lift_snd]
      exact Pi.lift_comp_π _ _

def schemeFibreEquiv : schemePoints G X ≃+
    fibreGroup (fun j => mapFieldPoints (L := L) (π j)) :=
  AddEquiv.ofBijective (schemeFibreMap π u v sq) (schemeFibre_bijective π u v sq)

theorem schemeFibreEquiv_smul (Δ : Subgroup (L ≃ₐ[K] L)) (g : Δ) (y : schemePoints G X) :
    letI := fibreGalois (fun j => mapFieldPoints (L:=L) (π j))
      (fun (σ : Δ) j x => mapFieldPoints_smul (π j) σ.val x)
    schemeFibreEquiv π u v sq (g • y) = g • schemeFibreEquiv π u v sq y := by
  letI := fibreGalois (fun j => mapFieldPoints (L:=L) (π j))
    (fun (σ : Δ) j x => mapFieldPoints_smul (π j) σ.val x)
  apply Subtype.ext
  apply Prod.ext
  · funext k
    exact mapFieldPoints_smul (u ≫ Pi.π (fun _ : I => B) k) g.val y
  · funext j
    exact mapFieldPoints_smul (v ≫ Pi.π H j) g.val y

end
end Q484.Height

