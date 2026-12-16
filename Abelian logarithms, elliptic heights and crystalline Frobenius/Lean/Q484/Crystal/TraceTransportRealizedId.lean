import Q484.Crystal.TraceTransportRealized
import Q484.Crystal.TraceTransportPathUniqueLocal

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  {L M J : Type*} {D₀ : Ideal R} {g : DividedPowers D₀} {N : ℕ}

set_option maxHeartbeats 1800000 in
theorem trace_transport_realized_id (P : PrimitiveCover R B C T B C T L M J)
    (i : L) (j : M) (real : P.realized g N)
    (left : P.left.f i = AlgHom.id R B) (right : P.right.f j = AlgHom.id R C)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) T]
    (b : B) (c : C) [IsLocalization.Away b T] [IsLocalization.Away c T] :
    P.homologyMap i j = LinearMap.id := by
  have bl : P.both.f (P.l i) = AlgHom.id R T := by
    apply IsLocalization.algHom_ext (Submonoid.powers b)
    apply AlgHom.ext
    intro x
    change P.both.f (P.l i) (algebraMap B T x) = algebraMap B T x
    rw [P.lf,left,AlgHom.id_apply]
  have br : P.both.f (P.r j) = AlgHom.id R T := by
    apply IsLocalization.algHom_ext (Submonoid.powers c)
    apply AlgHom.ext
    intro x
    change P.both.f (P.r j) (algebraMap C T x) = algebraMap C T x
    rw [P.rf,right,AlgHom.id_apply]
  have integral (w : Ω[T⁄R]) : P.both.integral (P.l i) (P.r j) w = 0 := by
    obtain ⟨K,d,pos,ht,_,_,⟨Q⟩⟩ := real.2.2
    let a := P.l i
    let z := P.r j
    have e : P.both.integral a z = P.both.integral a a := by
      rw [Q.ei]
      exact trace_path_unique_local W T d pos ht (Q.atlas.path a) (Q.atlas.path a)
        (Q.atlas.ev a a) (Q.atlas.ev a z) (Q.atlas.ev a a) (Q.atlas.ev a a)
        (Q.atlas.zero a) (Q.atlas.mem a z) (Q.atlas.zero a) (Q.atlas.mem a a)
        (fun _ => rfl) (fun x => by
          rw [Q.atlas.target,Q.atlas.target,← Q.ef]
          exact DFunLike.congr_fun (br.trans bl.symm) x)
    change P.both.integral a z w = 0
    rw [e]
    exact add_left_cancel ((P.both.triangle a a a w).symm.trans (add_zero _).symm)
  have hl (w : Ω[B⁄R]) : P.left.pull i w = w := by
    refine kahler_add_ext (P.left.pull i) LinearMap.id ?_ w
    intro x y
    rw [real.1,left,AlgHom.id_apply,AlgHom.id_apply,LinearMap.id_apply]
  have hr (w : Ω[C⁄R]) : P.right.pull j w = w := by
    refine kahler_add_ext (P.right.pull j) LinearMap.id ?_ w
    intro x y
    rw [real.2.1,right,AlgHom.id_apply,AlgHom.id_apply,LinearMap.id_apply]
  have one (z : ((Ω[B⁄R] × Ω[C⁄R]) × T)) : P.oneMap i j z = z := by
    apply Prod.ext
    · exact Prod.ext (hl _) (hr _)
    · change P.both.f (P.l i) z.2 - P.both.integral (P.l i) (P.r j)
        (KaehlerDifferential.map R R C T z.1.2) = z.2
      rw [integral,sub_zero,bl,AlgHom.id_apply]
  have hc : P.classes i j = LinearMap.id := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z =>
      have e : P.cycles i j z = z := Subtype.ext (one z.val)
      exact congrArg (Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R B C T) _
        (kahlerTotalSquare R B C T))) e
  apply LinearMap.ext
  intro x
  simp [PrimitiveCover.homologyMap,hc]

end Q484.Crystal
