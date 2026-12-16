import Q484.CrystalFull.LiftChart
import Q484.CrystalFull.LiftFamily
import Q484.CrystalFull.LiftValuation
import Q484.Crystal.InfPoints

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing MvPolynomial
universe u

set_option maxHeartbeats 1200000 in
theorem common_number_field_of_charts {K : Type u} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [DecidableEq K] {I : Type*} [Finite I]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (E : I → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (a : ∀ i, AddMonoid.End (E i).toAffine.Point)
    (b : ∀ i, AddMonoid.End (D i).toAffine.Point)
    (ns : ∀ i (n : ℤ), ∃ y, b i y ≠ n • y)
    (W : I → WeierstrassCurve B) [∀ i, (W i).IsElliptic]
    (he : ∀ i, (W i).map B.toSubring.subtype = E i)
    (hd : ∀ i, (W i).map (residue B) = D i)
    (poly : I → MvPolynomial Bool B)
    (A : I → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra B (A i)]
    [∀ i, Algebra (W i).toAffine.CoordinateRing (A i)]
    [∀ i, IsScalarTower B (W i).toAffine.CoordinateRing (A i)]
    [∀ i, IsLocalization.Away (aeval (traceRingCoords (W i).toAffine) (poly i)) (A i)]
    (S Y : ∀ i, Bool → A i)
    (hx : ∀ i, S i false = pdLocX (W i).toAffine (A i))
    (hy : ∀ i, S i true = pdLocY (W i).toAffine (A i))
    (t : ∀ i, (D i).toAffine.Point) (ht : ∀ i, t i ≠ 0)
    (htd : ∀ i, eval (affineCoords (D i).toAffine (t i)) (MvPolynomial.map (residue B) (poly i)) ≠ 0)
    (gen : ∀ i, TraceChartAction (B := ↥B) B.toSubring.subtype (S i) (Y i) (E i) (E i) (a i))
    (spec : ∀ i, TraceChartAction (residue B) (S i) (Y i) (D i) (D i) (b i)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, (∀ n : ℤ, ∃ x, a i x ≠ n • x) ∧
      (∃ r : (E i).toAffine.Point →+ (D i).toAffine.Point, Function.Surjective r ∧
        affineReduction B.toSubring.subtype (residue B) (E i).toAffine (D i).toAffine r ∧
        ∀ z, r (a i z) = b i (r z)) ∧
      ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
        (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F)),
        let j := (integralPart B.toSubring F).subtype
        V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E i ∧
        V.map ((residue B).comp j) = D i ∧
        represents (E i) (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) (a i) ∧
        represents (D i) (MvPolynomial.map ((residue B).comp j) ∘ U) (b i) := by
  haveI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  haveI : ∀ i, Infinite (D i).toAffine.Point := fun i => infinite_affine_points (D i).toAffine
  choose r surj red using fun i => reduction_chart_exists B (W i) (E i) (D i) (he i) (hd i)
  have graphs (i : I) := graph_of_model_chart B (W i).toAffine
    (aeval (traceRingCoords (W i).toAffine) (poly i)) (A i)
    (S i) (Y i) (hx i) (hy i) (E i) (D i)
    (he i).symm (hd i).symm (a i) (b i) (poly i) rfl (t i)
    (ht i) (htd i) (gen i) (spec i)
  obtain ⟨F,hF,hL,h⟩ := common_field_and_nonscalar B.toSubring (residue B)
    (fun x : B => (residue_ne_zero_iff_isUnit x).mp) L E D a b ns r surj red
    (fun i => by
      obtain ⟨T,ga,gb⟩ := graphs i
      exact ⟨W i,T,inferInstance,he i,hd i,ga,gb⟩)
  exact ⟨F,hF,hL,fun i => ⟨(h i).2.1,⟨r i,surj i,red i,(h i).1⟩,(h i).2.2⟩⟩

end Q484.CrystalFull


