import Q484.CrystalFull.LiftGraph
import Q484.CrystalFull.LiftModel

namespace Q484.CrystalFull

/-- Choose one finite field of definition for a finite list of geometric
endomorphisms, retaining the specified affine coordinates on each curve. -/
theorem finite_definition_of_marked_graphs
    {p : ℕ} [Fact p.Prime] {k I : Type*} [Field k] [DecidableEq k]
    [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] [Finite I]
    (C : I → WeierstrassCurve k) [∀ i, (C i).IsElliptic]
    (α : ∀ i, AddMonoid.End (C i).toAffine.Point)
    (alg : ∀ i, ∃ T, represents (C i) T (α i)) :
    ∃ F : IntermediateField (ZMod p) k, Finite F ∧
      ∀ i, ∃ (V : WeierstrassCurve F) (U : Bool × Bool → MvPolynomial Bool F),
        V.IsElliptic ∧ V.map (algebraMap F k) = C i ∧
          represents (C i) (MvPolynomial.map (algebraMap F k) ∘ U) (α i) := by
  classical
  letI := Fintype.ofFinite I
  choose T ht using alg
  choose s hs using fun i => model_and_graph (C i) (T i)
  let F := IntermediateField.adjoin (ZMod p) (↑(Finset.univ.biUnion s) : Set k)
  have dim : FiniteDimensional (ZMod p) F := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x _
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) x).isIntegral
  refine ⟨F,Module.finite_of_finite (ZMod p),fun i => ?_⟩
  have inc : ∀ x ∈ s i, x ∈ F.toSubfield.toSubring := by
    intro x hx
    change x ∈ F
    apply IntermediateField.subset_adjoin
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  obtain ⟨V,U,hV,hC,hU⟩ := hs i F.toSubfield.toSubring inc
  refine ⟨V,U,hV,hC,?_⟩
  have eq : MvPolynomial.map (algebraMap F k) ∘ U = T i := funext hU
  rw [eq]
  exact ht i

end Q484.CrystalFull
