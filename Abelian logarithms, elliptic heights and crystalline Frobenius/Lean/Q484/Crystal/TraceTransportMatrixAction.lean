import Q484.Crystal.TraceTransportBasis
import Q484.Crystal.TraceTransportRowMatrix

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {A B W : WeierstrassCurve.Affine R}
  {D₀ : Ideal R} {D₁ : Ideal S} {g : DividedPowers D₀} {d : DividedPowers D₁}
  {N M p r s q : ℕ}
set_option maxHeartbeats 5000000
noncomputable section

def TraceFrobAction.coords [A.IsElliptic] [W.IsElliptic] (P : TraceFrobAction g N A W q) :
    (R × R) →ₗ[R] (R × R) :=
  (traceTransportBasis A).equiv.symm.toLinearMap.comp
    ((P.cover.homologyMap P.start P.stop).comp (traceTransportBasis W).equiv.toLinearMap)

def TraceFrobAction.matrix [A.IsElliptic] [W.IsElliptic] (P : TraceFrobAction g N A W q) :
    Matrix (Fin 2) (Fin 2) R := traceTransportRowMatrix P.coords

theorem TraceFrobAction.matrix_id [W.IsElliptic] (P : TraceFrobAction g N W W 1) :
    P.matrix = 1 := by
  have e : P.coords = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (traceTransportBasis W).equiv.symm
      (P.cover.homologyMap P.start P.stop ((traceTransportBasis W).equiv x)) = x
    rw [TraceFrobAction.id P]
    exact LinearEquiv.symm_apply_apply _ _
  rw [matrix,e,traceTransportRowMatrix_id]

theorem TraceFrobAction.matrix_comp [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (P : TraceFrobAction g N B W (p^s)) (Q : TraceFrobAction g N A B (p^r))
    (H : TraceFrobAction g N A W (p^(r+s))) : H.matrix = P.matrix * Q.matrix := by
  have e : H.coords = Q.coords.comp P.coords := by
    apply LinearMap.ext
    intro x
    unfold coords
    rw [TraceFrobAction.comp P Q H]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  exact (congrArg traceTransportRowMatrix e).trans (traceTransportRowMatrix_comp _ _)

theorem TraceFrobAction.matrix_scalar [A.IsElliptic] [W.IsElliptic]
    (gg : g.IsDPMorphism d (algebraMap R S)) (P : TraceFrobAction g N A W q)
    (Q : TraceFrobAction d M (A.map (algebraMap R S)) (W.map (algebraMap R S)) q) :
    P.matrix.map (algebraMap R S) = Q.matrix := by
  refine traceTransportRowMatrix_map _ P.coords Q.coords ?_
  intro x
  apply (traceTransportBasis (A.map (algebraMap R S))).equiv.injective
  rw [← trace_transport_basis_scalar A S (P.coords x)]
  unfold coords
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [← trace_transport_basis_scalar W S x]
  exact TraceFrobAction.naturality gg P Q _

end
end Q484.Crystal
