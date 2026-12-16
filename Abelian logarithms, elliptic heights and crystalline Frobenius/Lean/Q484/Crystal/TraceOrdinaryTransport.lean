import Q484.Crystal.TraceTwistTower
import Q484.Crystal.FrobPullEval

namespace Q484.Crystal

theorem trace_torsion_transport {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (e : P ≃+ Q) (p : ℕ) :
    Nat.card {x : Q // p • x = 0} = Nat.card {x : P // p • x = 0} := by
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨e.symm x.val,by rw [← map_nsmul,x.property,map_zero]⟩
      invFun := fun y => ⟨e y.val,by rw [← map_nsmul,y.property,map_zero]⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      right_inv := fun y => Subtype.ext (e.symm_apply_apply y.val) }

theorem trace_ordinary_transport {L : Type*} [Field L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (E : WeierstrassCurve L) [E.IsElliptic]
    (h : Nat.card {x : E.toAffine.Point // p • x = 0} = p) (n : ℕ) :
    Nat.card {x : (inverseTwists p E n).toAffine.Point // p • x = 0} = p := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (trace_torsion_transport
      (curvePointEquiv (inverseTwists p E n).toAffine (frobeniusEquiv L p).symm) p).trans ih

end Q484.Crystal
