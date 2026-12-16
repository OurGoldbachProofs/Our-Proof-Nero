import Q473Plus.PlaneIsogeny

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix

variable {p : ℕ} [Fact p.Prime] {I J X Y G : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Group G] [DistribMulAction G X] [DistribMulAction G Y]

def actTate (g : G) (a : fullTate X p) : fullTate X p :=
  ⟨fun i => g • a.val i,by
    refine ⟨?_,fun i => ?_,rfl⟩
    · simp [a.property.1]
    · change p • (g • a.val (i+1)) = g • a.val i
      rw [smul_comm,a.property.2.1]⟩

theorem matrix_natural (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (g : G) (comm : ∀ x, f (g • x) = g • f x) :
    tateMatrix E F f * (LayerCoordinates.representation G E g).val =
      (LayerCoordinates.representation G F g).val * tateMatrix E F f := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro i
  simp only [Matrix.toLin'_apply]
  obtain ⟨a,ha⟩ := tateCoord_surjective E i
  have ht (z : fullTate X p) :
      (tateMatrix E F f).mulVec (tateCoord E z) = tateCoord F (onTate f p z) := by
    change (LinearMap.toMatrix' (integralMap E F f)).mulVec _ = _
    rw [LinearMap.toMatrix'_mulVec]
    change tateCoord F (onTate f p ((tateCoordEquiv E).symm (tateCoordEquiv E z))) = _
    rw [AddEquiv.symm_apply_apply]
  rw [← ha,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    tateCoord_action E g a (actTate g a) (fun _ => rfl),ht,ht]
  exact (tateCoord_action F g (onTate f p a) (onTate f p (actTate g a))
    (fun j => (comm (a.val j)).symm)).symm

end Q473Plus

