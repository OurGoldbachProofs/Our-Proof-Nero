import Q484.CrystalFull.LiftModel

namespace Q484.CrystalFull

/-- Restrict the chosen ring of integers in the ambient field to F. -/
def integralPart {K : Type*} [Field K] [CharZero K]
    (R : Subring K) (F : IntermediateField ℚ K) : Subring R :=
  F.toSubfield.toSubring.comap R.subtype

/-- A common field containing the original field, with a simultaneous
good model and graph in its restricted ring of integers. -/
theorem common_models {K I : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [Finite I]
    (R : Subring K) (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (W : I → WeierstrassCurve R) [∀ i, (W i).IsElliptic]
    (T : I → Bool × Bool → MvPolynomial Bool R) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, ∃ (V : WeierstrassCurve (integralPart R F))
        (U : Bool × Bool → MvPolynomial Bool (integralPart R F)),
        V.IsElliptic ∧ V.map (integralPart R F).subtype = W i ∧
        ∀ j, MvPolynomial.map (integralPart R F).subtype (U j) = T i j := by
  classical
  letI := Fintype.ofFinite I
  choose s hs using fun i => model_and_graph (W i) (T i)
  let all := (Finset.univ.biUnion s).image R.subtype
  let M := IntermediateField.adjoin ℚ (↑all : Set K)
  haveI : FiniteDimensional ℚ M := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x _
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  refine ⟨L ⊔ M,IntermediateField.finiteDimensional_sup _ _,le_sup_left,fun i => ?_⟩
  apply hs i
  intro x hx
  change R.subtype x ∈ L ⊔ M
  apply (show M ≤ L ⊔ M from le_sup_right)
  apply IntermediateField.subset_adjoin
  exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩,rfl⟩

end Q484.CrystalFull
