import Q484.CrystalFull.LiftSingleGraph
import Q484.CrystalFull.LiftAssemble
import Q484.CrystalFull.ResidueValuation

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
attribute [local instance] Ideal.Quotient.field
set_option backward.isDefEq.respectTransparency false

/-- A model over the restricted valuation ring, carrying one integral
coordinate formula for the two actions and the requested marking. -/
def DefinedMarkedGraph {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (F : IntermediateField ℚ K) (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
    (β : AddMonoid.End Y.toAffine.Point) : Prop :=
  ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
    (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
    (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
    (hE : E.toAffine.IsElliptic) (hD : D.toAffine.IsElliptic),
    letI := hE
    letI := hD
    ∃ (a : AddMonoid.End E.toAffine.Point) (b : AddMonoid.End D.toAffine.Point),
      let j := (integralPart B.toSubring F).subtype
      V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E ∧
      V.map ((residue B).comp j) = D ∧
      represents E (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) a ∧
      represents D (MvPolynomial.map ((residue B).comp j) ∘ U) b ∧
      ∃ f : D.toAffine.Point ≃+ Y.toAffine.Point, traceLinearCoords f ∧
        ∀ x, f (b x) = β (f x)

set_option maxHeartbeats 4000000 in
theorem common_graph_of_individual_reductions
    {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] [CommRing A] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] [Algebra A B] (G : Type*) [Group G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (P : Ideal A) [P.IsMaximal] [(maximalIdeal B).LiesOver P]
    [Normal (A ⧸ P) (B ⧸ maximalIdeal B)]
    [Subsingleton ((A ⧸ P) →+* ResidueField B)]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    {I k : Type*} [Finite I] [Field k] [Algebra (A ⧸ P) k]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (v : k →+* ResidueField B)
    (V : I → WeierstrassCurve k) (T : I → Bool × Bool → MvPolynomial Bool k)
    (Y : I → WeierstrassCurve (ResidueField B)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (hY : ∀ i, (V i).map v = Y i)
    (hβ : ∀ i, represents (Y i) (MvPolynomial.map v ∘ T i) (β i))
    (single : ∀ i, Nonempty (MarkedReduction B (V i) (T i))) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, DefinedMarkedGraph B F (Y i) (β i) := by
  let m (i : I) := Classical.choice (single i)
  letI : ∀ i, (m i).model.IsElliptic := fun i => (m i).good
  letI : ∀ i, (m i).generic.IsElliptic := fun i => (m i).goodGeneric
  letI : ∀ i, (m i).special.IsElliptic := fun i => (m i).goodSpecial
  letI : ∀ i, (m i).target.IsElliptic := fun i => (m i).goodTarget
  obtain ⟨σ,g,ρ,ok⟩ := align_valuation_automorphisms_profinite B G P
    (fun i => (m i).embedding) v
  letI : ∀ i, ((m i).generic.map (σ i).toRingHom).IsElliptic := fun i =>
    ⟨by rw [WeierstrassCurve.map_Δ]; exact (m i).generic.isUnit_Δ.map _⟩
  letI : ∀ i, ((m i).special.map (ρ i).toRingHom).IsElliptic := fun i =>
    ⟨by rw [WeierstrassCurve.map_Δ]; exact (m i).special.isUnit_Δ.map _⟩
  obtain ⟨F,hF,hL,h⟩ := common_field_corrected_point_lifts B L
    (fun i => (m i).target) (fun i => (m i).action) (fun i => (m i).model)
    (fun i => (m i).generic) (fun i => (m i).special) (fun i => (m i).he)
    (fun i => (m i).hd) (fun i => (m i).marking) (fun i => (m i).lift)
    (fun i => (m i).generic_graph) (fun i => (m i).reduction)
    (fun i => (m i).residueRule) (fun i => (m i).commutes)
    (fun i => (m i).embedding) v V T Y β (fun i => (m i).equation) hY
    (fun i => (m i).graph) hβ (fun i => (m i).linear)
    (fun i => (g i).toRingHom) σ ρ (fun i => (ok i).2.2) (fun i => (ok i).2.1)
    (fun i => (ok i).1)
  refine ⟨F,hF,hL,fun i => ?_⟩
  obtain ⟨W,U,a,b,rest⟩ := h i
  exact ⟨W,U,(m i).generic.map (σ i).toRingHom,(m i).special.map (ρ i).toRingHom,
    inferInstance,inferInstance,a,b,rest⟩

end Q484.CrystalFull
