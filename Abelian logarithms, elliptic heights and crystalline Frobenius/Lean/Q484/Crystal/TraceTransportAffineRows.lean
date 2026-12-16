import Q484.Crystal.TraceTransportBasis
import Q484.Crystal.TraceTransportRowMatrix
import Q484.Crystal.PDOverlapForms

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential
universe u
set_option maxHeartbeats 3200000

variable {R : Type u} [CommRing R] {L M J : Type*}

private theorem trace_affine_representative
    {B C T U V S : Type u} [CommRing B] [CommRing C] [CommRing T]
    [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
    [Algebra R U] [Algebra R V] [Algebra R S]
    [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
    [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
    (P : PrimitiveCover R B C T U V S L M J) (i : L) (j : M)
    (X : TraceCechBasis R B C T) (Y : TraceCechBasis R U V S) (p q : R × R)
    (e : P.homologyMap i j (X.equiv p) = Y.equiv q) :
    ∃ a : U, P.left.pull i (X.vector p).val.1.1 - (Y.vector q).val.1.1 = D R U a := by
  have h := congrArg (curveCechForms R U V S) e
  simp only [PrimitiveCover.homologyMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, trace_basis_forms_equiv] at h
  change Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R U V S) _
    (kahlerTotalSquare R U V S)) (P.cycles i j (X.vector p)) =
    Submodule.Quotient.mk (Y.vector q) at h
  rw [Submodule.Quotient.eq] at h
  obtain ⟨u,hu⟩ := h
  exact ⟨u.1, congrArg (fun z : LinearMap.ker (kahlerTotalNext R U V S) =>
    z.val.1.1) hu.symm⟩

theorem trace_affine_pull_eq {B U : Type u} [CommRing B] [CommRing U]
    [Algebra R B] [Algebra R U] (P : PrimitiveSystem R B U L) (i : L)
    (h : ∀ x y, P.pull i (x • D R B y) = P.f i x • D R U (P.f i y)) :
    P.pull i = pdPull (P.f i) := by
  apply LinearMap.ext
  intro w
  have hw : w ∈ Submodule.span B (Set.range (D R B)) := by
    rw [span_range_derivation]
    trivial
  suffices ∀ c : B, P.pull i (c • w) = pdPull (P.f i) (c • w) by simpa using this 1
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,rfl⟩ := hz
    intro x
    rw [h,pdPull_smul,pdPull_D]
  | zero => simp
  | add x y _ _ hx hy => intro c; simp only [smul_add,map_add,hx,hy]
  | smul a x _ hx => intro c; rw [smul_smul,hx]

variable (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic]

def traceAffineOmega : KaehlerDifferential R W.CoordinateRing :=
  (traceTransportBasis W).ω.val.1.1

theorem trace_affine_omega_dx :
    D R W.CoordinateRing (traceFrobX W) =
      (2*traceFrobY W + algebraMap R W.CoordinateRing W.a₁*traceFrobX W +
        algebraMap R W.CoordinateRing W.a₃) • traceAffineOmega W :=
  (Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))).1

theorem trace_affine_omega_dy :
    D R W.CoordinateRing (traceFrobY W) =
      (3*(traceFrobX W)^2 + 2*algebraMap R W.CoordinateRing W.a₂*traceFrobX W +
        algebraMap R W.CoordinateRing W.a₄ - algebraMap R W.CoordinateRing W.a₁*traceFrobY W) •
        traceAffineOmega W :=
  (Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))).2.1

theorem trace_affine_basis_vector (p : R × R) :
    ((traceTransportBasis W).vector p).val.1.1 =
      p.1 • traceAffineOmega W + p.2 • ((-traceFrobX W) • traceAffineOmega W) := by
  have h : (traceTransportBasis W).η.val.1.1 = (-traceFrobX W) • traceAffineOmega W :=
    congrArg (fun z => z.1.1)
      (Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))).2.2.2.2
  change p.1 • traceAffineOmega W + p.2 • (traceTransportBasis W).η.val.1.1 = _
  rw [h]

variable (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) L M J) (i : L) (j : M)

def traceAffineCoords : (R × R) →ₗ[R] (R × R) :=
  (traceTransportBasis A).equiv.symm.toLinearMap.comp
    ((P.homologyMap i j).comp (traceTransportBasis W).equiv.toLinearMap)

def traceAffineRows : Matrix (Fin 2) (Fin 2) R :=
  traceTransportRowMatrix (traceAffineCoords A W P i j)

theorem trace_transport_affine_rows :
    ∃ a b : A.CoordinateRing,
      P.left.pull i (traceAffineOmega W) -
        (traceAffineRows A W P i j 0 0 • traceAffineOmega A +
         traceAffineRows A W P i j 0 1 • ((-traceFrobX A) • traceAffineOmega A)) = D R A.CoordinateRing a ∧
      P.left.pull i ((-traceFrobX W) • traceAffineOmega W) -
        (traceAffineRows A W P i j 1 0 • traceAffineOmega A +
         traceAffineRows A W P i j 1 1 • ((-traceFrobX A) • traceAffineOmega A)) = D R A.CoordinateRing b := by
  have aux (p : R × R) := trace_affine_representative P i j
    (traceTransportBasis W) (traceTransportBasis A) p (traceAffineCoords A W P i j p)
    ((traceTransportBasis A).equiv.apply_symm_apply _).symm
  obtain ⟨a,ha⟩ := aux (1,0)
  obtain ⟨b,hb⟩ := aux (0,1)
  rw [trace_affine_basis_vector, trace_affine_basis_vector] at ha hb
  simp only [one_smul,zero_smul,add_zero,zero_add] at ha hb
  exact ⟨a,b,ha,hb⟩

theorem trace_transport_affine_rows_pull
    (h : ∀ x y, P.left.pull i (x • D R W.CoordinateRing y) =
      P.left.f i x • D R A.CoordinateRing (P.left.f i y)) :
    ∃ a b : A.CoordinateRing,
      pdPull (P.left.f i) (traceAffineOmega W) -
        (traceAffineRows A W P i j 0 0 • traceAffineOmega A +
         traceAffineRows A W P i j 0 1 • ((-traceFrobX A) • traceAffineOmega A)) = D R A.CoordinateRing a ∧
      pdPull (P.left.f i) ((-traceFrobX W) • traceAffineOmega W) -
        (traceAffineRows A W P i j 1 0 • traceAffineOmega A +
         traceAffineRows A W P i j 1 1 • ((-traceFrobX A) • traceAffineOmega A)) = D R A.CoordinateRing b := by
  rw [← trace_affine_pull_eq P.left i h]
  exact trace_transport_affine_rows A W P i j

end
end Q484.Crystal
