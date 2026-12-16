import Q484.CrystalFull.LiftAll
import Q484.CrystalFull.LiftReduction
import Q484.CrystalFull.LiftRationalDefinition

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

set_option maxHeartbeats 1800000 in
theorem DefinedMarkedGraph.specializes {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] [IsAlgClosed K]
    {B : ValuationSubring K} [DecidableEq (ResidueField B)]
    {F : IntermediateField ℚ K} {Y : WeierstrassCurve (ResidueField B)} [Y.IsElliptic]
    {β : AddMonoid.End Y.toAffine.Point} (h : DefinedMarkedGraph B F Y β)
    (ns : ∀ n : ℤ, β ≠ (n : AddMonoid.End Y.toAffine.Point)) :
    ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
      (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
      (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
      (hE : E.IsElliptic) (hD : D.IsElliptic),
      letI := hE
      letI := hD
      ∃ (a : AddMonoid.End E.toAffine.Point)
        (r : E.toAffine.Point →+ D.toAffine.Point) (f : D.toAffine.Point ≃+ Y.toAffine.Point),
        let j := (integralPart B.toSubring F).subtype
        V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E ∧
        V.map ((residue B).comp j) = D ∧
        represents E (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) a ∧
        (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
        TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
        traceLinearCoords f ∧ ∀ x, f (r (a x)) = β (f (r x)) := by
  obtain ⟨V,U,E,D,hE,hD,a,b,hV,he,hd,ha,hb,f,hf,hf'⟩ := h
  letI : E.IsElliptic := hE
  letI : D.IsElliptic := hD
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  letI : Infinite D.toAffine.Point := infinite_affine_points D.toAffine
  let j := (integralPart B.toSubring F).subtype
  have eg : E = (V.map j).map B.toSubring.subtype := by rw [WeierstrassCurve.map_map]; exact he.symm
  have ed : D = (V.map j).map (residue B) := by rw [WeierstrassCurve.map_map]; exact hd.symm
  obtain ⟨r,surj,hr⟩ := trace_valuation_reduction_of_model B (V.map j) E D eg ed
  have chart := affine_reduction_of_residue (R := ↥B) _ _ E D r hr
  have comm := reduction_from_graphs (R := ↥B) B.toSubring.subtype Subtype.val_injective
    (residue B) (fun _ => residue_ne_zero_iff_isUnit _ |>.mp) E D r surj chart a b
    (MvPolynomial.map j ∘ U)
    (by simpa only [Function.comp_def,MvPolynomial.map_map,j] using ha)
    (by simpa only [Function.comp_def,MvPolynomial.map_map,j] using hb)
  have nonscalar := nonscalar_of_reduction r surj a b comm
    (nonscalar_pointwise _ (nonscalar_through_marking f b β hf' ns))
  exact ⟨V,U,E,D,hE,hD,a,r,f,hV,he,hd,ha,nonscalar,surj,hr,hf,
    fun x => (congrArg f (comm x)).trans (hf' _)⟩

end Q484.CrystalFull
