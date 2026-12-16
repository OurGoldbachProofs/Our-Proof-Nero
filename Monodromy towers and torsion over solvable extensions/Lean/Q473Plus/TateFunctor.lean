import Q473Plus.TateAction

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {N M X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

def onTate (f : X →+ Y) (p : ℕ) : fullTate X p →+ fullTate Y p where
  toFun a := ⟨fun i => f (a.val i),by
    refine ⟨?_,fun i => ?_,rfl⟩
    · exact (congrArg f a.property.1).trans (map_zero f)
    · exact (map_nsmul f p _).symm.trans (congrArg f (a.property.2.1 i))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero f)
  map_add' a b := Subtype.ext (funext fun i => map_add f (a.val i) (b.val i))

noncomputable def coordMap (E : LayerCoordinates p N X) (F : LayerCoordinates p M Y)
    (f : X →+ Y) : (N → ℤ_[p]) →+ (M → ℤ_[p]) :=
  (tateCoordEquiv F).toAddMonoidHom.comp ((onTate f p).comp (tateCoordEquiv E).symm.toAddMonoidHom)

theorem coord_comp (E : LayerCoordinates p N X) (F : LayerCoordinates p M Y)
    (f : X →+ Y) (u : Y →+ X) (h : ∀ x, u (f x) = p • x)
    (v : N → ℤ_[p]) : coordMap F E u (coordMap E F f v) = p • v := by
  have eq (a : fullTate X p) : onTate u p (onTate f p a) = p • a :=
    Subtype.ext (funext fun i => h (a.val i))
  simp only [coordMap,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply,eq,map_nsmul,AddEquiv.apply_symm_apply]

theorem coord_map_mod (E : LayerCoordinates p N X) (F : LayerCoordinates p M Y)
    (f : X →+ Y) (v : N → ℤ_[p]) (n : ℕ) (hn : 0 < n) (j : M) :
    PadicInt.toZModPow n (coordMap E F f v j) =
      F.coord n hn (component (onTate f p ((tateCoordEquiv E).symm v)) n) j :=
  tateCoord_spec F _ n hn j

end Q473Plus
