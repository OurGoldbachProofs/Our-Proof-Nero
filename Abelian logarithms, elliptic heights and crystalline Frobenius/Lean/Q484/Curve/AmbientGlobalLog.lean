import Q484.Curve.AmbientOpenLog
import Q484.Curve.AmbientDenseCover
import Q484.Curve.AmbientLogGerm

namespace Q484.Curve
open Q484.Geometry Filter Topology AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CompleteSpace L]
  [CharZero L] [Algebra K L] {d : ℕ} {A : AbelianVariety K}

set_option maxHeartbeats 1800000 in
theorem ambient_global_log (E : VectorExtension A) (C : E.parameters (Fin d))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good : E.goodParameters C)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (dense : DenseRange (restrictPoints E.total (fieldPointArrow K L))) :
    ∃ H : E.ambientPoints L →+ (Fin d → L), Continuous H ∧
      (∀ x, H (restrictPoints E.total (fieldPointArrow K L) x) = log x) ∧ AmbientLogGerm E C H := by
  letI := E.ambientTopologicalAddGroup L
  obtain ⟨U,t,exp,ho,add,ct,compat,left,right,he,h0,ha,hd,han,w,hw,hw0,eq⟩ :=
    ambient_open_log E C p good log hn
  have cover := ambient_dense_cover E p dense U ho
  obtain ⟨H,hH,onU,_⟩ := dense_local_log_extension L (S := Set.univ) dense_univ U ho
    (fun x _ => cover x) t add ct
  refine ⟨H,hH,?_,?_⟩
  · intro x
    obtain ⟨n,hpos,hx⟩ := cover (restrictPoints E.total (fieldPointArrow K L) x)
    rw [← map_nsmul] at hx
    have e := (onU _ hx).trans (compat _ hx)
    rw [map_nsmul,map_nsmul,map_nsmul] at e
    have hz : n • (H (restrictPoints E.total (fieldPointArrow K L) x) - log x) = 0 := by
      rw [smul_sub,e,sub_self]
    rw [← Nat.cast_smul_eq_nsmul L] at hz
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hpos.ne'))
  · subst t
    refine ⟨exp,w,he,h0,ha,hd,han,hw,hw0,?_,right,?_⟩
    · filter_upwards [ho.mem_nhds U.zero_mem] with x hx
      exact left x hx
    · filter_upwards [ho.mem_nhds U.zero_mem] with x hx
      exact onU x hx

end Q484.Curve
