import Q484.Crystal.TraceTransportPlaneLevel
import Q484.Crystal.TraceTransportFrobBasis
import Q484.Crystal.TraceTransportOverlapTower

namespace Q484.Crystal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {L M : Type*}

private def traceUnopRing (B : Type u) [CommRing B] : Bᵐᵒᵖ →+* B where
  toFun := MulOpposite.unop
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_comm (MulOpposite.unop b) (MulOpposite.unop a)

local instance traceRightModule (B : Type u) [CommRing B] [Algebra R B] :
    Module Bᵐᵒᵖ (KaehlerDifferential R B) :=
  Module.compHom _ (traceUnopRing B)

local instance traceCentral (B : Type u) [CommRing B] [Algebra R B] :
    IsCentralScalar B (KaehlerDifferential R B) := ⟨fun _ _ => rfl⟩

local instance traceTower (B : Type u) [CommRing B] [Algebra R B] :
    IsScalarTower R Bᵐᵒᵖ (KaehlerDifferential R B) where
  smul_assoc r b x := by
    change (r • MulOpposite.unop b) • x = r • (MulOpposite.unop b • x)
    exact smul_assoc _ _ _

set_option maxHeartbeats 5000000 in
theorem trace_transport_curve_level (A W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (g : DividedPowers D₀) (m : R) (hm : D₀ = Ideal.span {m})
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0)
    (q : ℕ) (x y : L → A.CoordinateRing) (t z : M → pdInfinityRing A)
    (bu : ∀ i, (W.map (algebraMap R A.CoordinateRing)).Equation (x i) (y i))
    (bv : ∀ i, pdInfinityEq W (t i) (z i) = 0)
    (left : ∀ i, let r := Ideal.Quotient.mk (D₀.map (algebraMap R A.CoordinateRing))
                 r (x i) = r ((traceFrobX A)^q) ∧ r (y i) = r ((traceFrobY A)^q))
    (right : ∀ i, let r := Ideal.Quotient.mk (D₀.map (algebraMap R (pdInfinityRing A)))
                  r (t i) = r ((traceFrobT A)^q) ∧ r (z i) = r ((traceFrobZ A)^q)) :
    letI := traceTransportOverlapAlgebra A
    letI := trace_transport_overlap_tower A
    letI := traceTransportOverlapAlgebra W
    letI := trace_transport_overlap_tower W
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) L M (L ⊕ M),
      (∀ i, P.left.f i (traceFrobX W) = x i ∧ P.left.f i (traceFrobY W) = y i) ∧
      (∀ i, P.right.f i (traceFrobT W) = t i ∧ P.right.f i (traceFrobZ W) = z i) ∧
      (∀ i j r s, P.homologyMap i j = P.homologyMap r s) ∧
      P.realized g (p^n) := by
  letI := traceTransportOverlapAlgebra A
  letI := trace_transport_overlap_tower A
  letI := traceTransportOverlapAlgebra W
  letI := trace_transport_overlap_tower W
  exact trace_transport_plane_level (S := pdAffineIntersection A) (T := pdAffineIntersection W)
    W g m hm hp hn q (traceFrobX A) (traceFrobY A) (traceFrobT A) (traceFrobZ A)
    (trace_transport_overlap_coordinates A).1 (trace_transport_overlap_coordinates A).2
    x y t z bu bv left right (trace_transport_overlap_coordinates W).1
    (trace_transport_overlap_coordinates W).2

end
end Q484.Crystal
