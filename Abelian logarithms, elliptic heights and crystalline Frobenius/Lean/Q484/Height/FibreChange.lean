import Q484.Height.FibreGalois

namespace Q484.Height

variable {I A B : Type} [LinearOrder I] [AddCommGroup A] [AddCommGroup B]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
  (b : B ≃+ A) (π : ∀ j, H j →+ B)

/-- Change the realization of the common base, retaining the points
in all single-character extensions. -/
def fibreChange :
    fibreGroup π ≃+ fibreGroup (fun j => b.toAddMonoidHom.comp (π j)) where
  toFun x := ⟨(fun k => b (x.val.1 k), x.val.2), fun j => congrArg b (x.property j)⟩
  invFun x := ⟨(fun k => b.symm (x.val.1 k), x.val.2), fun j =>
    b.injective ((x.property j).trans (b.apply_symm_apply _).symm)⟩
  left_inv x := Subtype.ext (Prod.ext (funext fun k => b.symm_apply_apply (x.val.1 k)) rfl)
  right_inv x := Subtype.ext (Prod.ext (funext fun k => b.apply_symm_apply (x.val.1 k)) rfl)
  map_add' x y := Subtype.ext (Prod.ext (funext fun k => map_add b (x.val.1 k) (y.val.1 k)) rfl)

theorem fibreChange_projection (x : fibreGroup π) :
    fibreProjection (fun j => b.toAddMonoidHom.comp (π j)) (fibreChange b π x) =
      fun k => b (fibreProjection π x k) := rfl

theorem fibreChange_component (j : PairIndex I) (x : fibreGroup π) :
    fibreComponent (fun t => b.toAddMonoidHom.comp (π t)) j (fibreChange b π x) =
      fibreComponent π j x := rfl

variable {Γ : Type*} [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ B]
  [∀ j, DistribMulAction Γ (H j)]
  (hb : ∀ (g : Γ) y, b (g • y) = g • b y)
  (hp : ∀ (g : Γ) j y, π j (g • y) = g • π j y)

include hb hp in
theorem fibreChange_comm (g : Γ) (j : PairIndex I) (y : H j) :
    (b.toAddMonoidHom.comp (π j)) (g • y) = g • (b.toAddMonoidHom.comp (π j)) y :=
  (congrArg b (hp g j y)).trans (hb g (π j y))

theorem fibreChange_smul (g : Γ) (x : fibreGroup π) :
    letI := fibreGalois π hp
    letI := fibreGalois (fun j => b.toAddMonoidHom.comp (π j)) (fibreChange_comm b π hb hp)
    fibreChange b π (g • x) = g • fibreChange b π x := by
  letI := fibreGalois π hp
  letI := fibreGalois (fun j => b.toAddMonoidHom.comp (π j)) (fibreChange_comm b π hb hp)
  exact Subtype.ext (Prod.ext (funext fun k => hb g (x.val.1 k)) rfl)

end Q484.Height
