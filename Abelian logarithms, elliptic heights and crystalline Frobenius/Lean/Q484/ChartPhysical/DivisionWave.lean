import Q484.ChartPhysical.DivisionLeft
import Q484.Readout.NodeCenters
import Q484.FourierCut.GridShiftPhase

namespace Q484.ChartPhysical
open Q484.Mixed Q484.FourierCut Q484.Readout Q484.Main
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem waveMatrix {d N : ℕ} [NeZero N]
    (T : (Fin d → ZMod N) ≃+ (Fin d → ZMod N)) :
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∀ x, g.val.mulVec x = T x := by
  let A := T.toAddMonoidHom.toZModLinearMap N
  let B := T.symm.toAddMonoidHom.toZModLinearMap N
  have hl : B.comp A = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact T.symm_apply_apply x
  have hr : A.comp B = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact T.apply_symm_apply x
  refine ⟨⟨LinearMap.toMatrix' A,LinearMap.toMatrix' B,?_,?_⟩,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hr,LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp,hl,LinearMap.toMatrix'_id]
  · intro x
    change (LinearMap.toMatrix' A).mulVec x = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl

variable {n N : ℕ} [NeZero N]
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem divisionWave (p : (Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N))
    (s : FullGrid (Fin n) N ≃+ FullGrid (Fin n) N) :
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∀ x : G,
      flattenOne n N (nodeCenterPerm p.toEquiv (s (divisionGridEquiv n N x))) =
        residuePoint (g.val.mulVec x.toAdd) := by
  have hpoint (x : G) : flattenOne n N (divisionGridEquiv n N x) = residuePoint x.toAdd :=
    (flattenOne n N).apply_symm_apply _
  have hrow (x : G) : shiftRow (flattenShift n) (divisionGridEquiv n N x) = x.toAdd := by
    funext i
    rw [← flattenShift_row, hpoint]
    exact ZMod.natCast_zmod_val _
  let q : FullGrid (Fin n) N ≃+ (Fin d → ZMod N) := {
    toFun := shiftRow (flattenShift n)
    invFun := fun y => divisionGridEquiv n N (Multiplicative.ofAdd y)
    left_inv := by
      intro y
      obtain ⟨x,rfl⟩ := (divisionGridEquiv n N).surjective y
      exact congrArg (divisionGridEquiv n N) (congrArg Multiplicative.ofAdd (hrow x))
    right_inv := fun y => hrow (Multiplicative.ofAdd y)
    map_add' := fun x y => funext (shiftRow_add (flattenShift n) x y) }
  let c : FullGrid (Fin n) N ≃+ FullGrid (Fin n) N := {
    toEquiv := nodeCenterPerm p.toEquiv
    map_add' := by
      intro x y
      exact Prod.ext rfl (Prod.ext (map_add p _ _) (funext fun _ => map_add p _ _)) }
  obtain ⟨g,hg⟩ := waveMatrix (((q.symm.trans s).trans c).trans q)
  refine ⟨g,fun x => ?_⟩
  rw [hg]
  let y := nodeCenterPerm p.toEquiv (s (divisionGridEquiv n N x))
  change flattenOne n N y = residuePoint (q y)
  obtain ⟨z,hz⟩ := (divisionGridEquiv n N).surjective y
  rw [← hz, hpoint]
  exact congrArg residuePoint (hrow z).symm

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.divisionWave
