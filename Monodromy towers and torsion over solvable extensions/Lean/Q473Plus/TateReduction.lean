import Q473Plus.TateMatrix

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def mapKilled (f : X →+ Y) (p n : ℕ) : killedBy X p n →+ killedBy Y p n where
  toFun x := ⟨f x.val, by
    change p^n • f x.val = 0
    rw [← map_nsmul,show p^n • x.val = 0 from x.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

theorem tateMatrix_reduce (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (n : ℕ) (hn : 0 < n) (x : killedBy X p n) :
    ((tateMatrix E F f).map (PadicInt.toZModPow n)).mulVec (E.coord n hn x) =
      F.coord n hn (mapKilled f p n x) := by
  let v : I → ℤ_[p] := fun i => ((E.coord n hn x i).val : ℤ_[p])
  have hv (i : I) : PadicInt.toZModPow n (v i) = E.coord n hn x i := by
    simp [v]
  have he : component ((tateCoordEquiv E).symm v) n = x := by
    apply (E.coord n hn).injective
    funext i
    rw [← tateCoord_spec]
    change PadicInt.toZModPow n (tateCoordEquiv E ((tateCoordEquiv E).symm v) i) = _
    rw [AddEquiv.apply_symm_apply,hv]
  have hx : component (onTate f p ((tateCoordEquiv E).symm v)) n = mapKilled f p n x :=
    congrArg (mapKilled f p n) he
  funext j
  rw [← hx,← coord_map_mod]
  have l : (tateMatrix E F f).mulVec v = coordMap E F f v := by
    change (LinearMap.toMatrix' (integralMap E F f)).mulVec v = integralMap E F f v
    simp
  rw [← l]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,hv]

end Q473Plus
