import Q484.Crystal.TracePairPrincipal
import Q484.Crystal.TracePrincipalLocal
import Q484.Crystal.TraceCurveValuations

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {L U : Type*} [Field L] [IsAlgClosed L] [Field U] [Algebra L U]
theorem trace_smooth_valuations (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (F : V.Point → U →ₐ[L] LaurentSeries L)
    (R : Subalgebra L U) [IsFractionRing R U]
    (u v : R) (hR : R = Algebra.adjoin L ({(u : U),(v : U)} : Set U))
    (src : (v : U)^2 + algebraMap L U V.a₁*(u : U)*(v : U) + algebraMap L U V.a₃*(v : U) =
      (u : U)^3 + algebraMap L U V.a₂*(u : U)^2 + algebraMap L U V.a₄*(u : U) + algebraMap L U V.a₆)
    (expansion : ∀ x y : L, ∀ hp : V.Nonsingular x y,
      traceExpansion (F (Point.some x y hp) u) x ∧ traceExpansion (F (Point.some x y hp) v) y) :
    traceAffineValuations F R := by
  classical
  have hfg : R.FG := by
    refine ⟨{(u : U), (v : U)}, ?_⟩
    simpa using hR.symm
  have hft : Algebra.FiniteType L R := R.fg_iff_finiteType.mp hfg
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing L R
  refine trace_affine_valuations F R ?_ ?_
  · intro m hm' hm
    obtain ⟨g,hg,hp⟩ := trace_affine_support V R u v hR src m hm
    have hker : m = RingHom.ker g := Ideal.ext hg
    obtain ⟨a,b,he,hab⟩ := trace_secant V u v g (Subtype.ext src) hp
    apply trace_principal_local R m
    intro S _ _ _ _ _
    apply trace_pair_principal (S := S) m _ _ (hker.trans (trace_maximal_pair R u v hR g))
    exact ⟨a,b,he,by simpa only [hg] using hab⟩
  intro m hm
  obtain ⟨g,hg,hp⟩ := trace_affine_support V R u v hR src m hm
  obtain ⟨hu,hv⟩ := expansion _ _ hp
  let q := Point.some (g u) (g v) hp
  have h := trace_residue_pair R u v hR (F q) g hu hv
  exact ⟨q,fun a => by rw [(h a).1]; exact hg a,fun a => (h a).2⟩

end Q484.Crystal


