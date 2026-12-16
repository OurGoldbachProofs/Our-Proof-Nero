import Q484.CrystalFull.LiftGraph
import Q484.Crystal.TraceTwoAuto

namespace Q484.CrystalFull
open Q484.Crystal Filter

theorem graph_of_nonzero_rational {k : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [Infinite k]
    (C : WeierstrassCurve k) [C.IsElliptic] (a : AddMonoid.End C.toAffine.Point)
    (rat : TraceRationalMap a) (nz : a ≠ 0) :
    ∃ T, represents C T a := by
  have fin : Finite a.ker := trace_rational_finite a rat nz (trace_two_surjective_auto _)
  have avoid : ∀ᶠ x in cofinite, a x ≠ 0 := by
    apply eventually_cofinite.mpr
    apply (Set.toFinite (a.ker : Set C.toAffine.Point)).subset
    intro x hx
    exact AddMonoidHom.mem_ker.mpr (not_not.mp hx)
  obtain ⟨P,Q,h⟩ := rat
  refine ⟨fun j => if j.1 then Q j.2 else P j.2,?_⟩
  unfold represents
  filter_upwards [h,avoid,show ∀ᶠ x in cofinite, x ∈ affineOpen C.toAffine from
    affineOpen_finite _] with x hx ha h0
  exact ⟨h0,fun i => (hx i).1,ha,fun i => (hx i).2.symm⟩

end Q484.CrystalFull

