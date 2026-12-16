import Q484.Geometry.RegularBasis
import Q484.Geometry.GlobalCover
import Q484.Geometry.SmoothChart
import Q484.Geometry.UniversalQuotient
import Q484.Rank.BostDimension

namespace Q484.Geometry
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

private theorem smallChartForProjection {K L : Type} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    {A : AbelianVariety K} (E : VectorExtension A)
    {n : ℕ} (C : E.parameters (Fin n)) (hc : E.goodParameters C) :
    ∃ U : AddSubgroup E.points, (∀ y : U, pointSupport E.total (y : E.points).toMul ∈ C.U) ∧
      ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ m • x ∈ U := by
  let i := restrictPoints E.total (fieldPointArrow K L)
  let W := {y : E.ambientPoints L | y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U}
  have hw : IsOpen W := fieldPoint_domain_open (A := E.total) (L := L) C.U
  have hpoint (x : E.points) : i x ∈ W ↔ pointSupport E.total x.toMul ∈ C.U := by
    change x.toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U ↔
      x.toMul.left (⊥ : PrimeSpectrum K) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
  have hz : (0 : E.ambientPoints L) ∈ W := by
    rw [← map_zero i]
    exact (hpoint 0).mpr C.he
  obtain ⟨H,ho,hs⟩ := E.regular_open_subgroup_basis p L C hc W (hw.mem_nhds hz)
  refine ⟨H.comap i, fun y => (hpoint y).mp (hs y.property), ?_⟩
  intro x
  obtain ⟨m,hm,hmem⟩ := E.cover_open_subgroup p H ho x
  refine ⟨m,hm,?_⟩
  change i (m • x) ∈ H
  rwa [map_nsmul]

theorem abelian_of_bost_universal
    (dimension : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      [Algebra.IsAlgebraic ℚ K] (A : AbelianVariety K), Q484.Rank.BostDimension A)
    (univ : allPlacesUniversalLogarithm) : allPlacesAbelianLogarithm := by
  intro K _ _ _ _ p _ L _ _ _ _ _ _ dense A g D hd
  obtain ⟨E,hu⟩ := VectorExtension.exists_universal_of_classification (dimension K A).classification
  obtain ⟨n,C,j,h,hc,hpull⟩ := E.adapted_chart D hd
  obtain ⟨U,hu',cover⟩ := smallChartForProjection (L := L) p E C hc
  obtain ⟨hπ,H⟩ := univ K p L dense A E hu
  obtain ⟨log,hnorm,hind⟩ := H n C hc
  let π := E.project (fieldSource K)
  let f : E.points →+ (Fin g → L) := {
    toFun := fun x => log x ∘ j
    map_zero' := by funext i; simp
    map_add' := by intro x y; funext i; simp }
  have had := E.adapted_of_pull (L := L) C D j U h hpull hu'
  have hadapt : ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ ∀ a : ℕ, 0 < a →
      ∀ᶠ k : ℕ in atTop, (E.parameterValues (L := L) C ((p^k) • ((a*m) • x))) ∘ j =
        A.parameterValues D (π ((p^k) • ((a*m) • x))) := by
    intro x
    obtain ⟨m,hm,hx⟩ := cover x
    refine ⟨m,hm,fun a _ => Eventually.of_forall fun k => ?_⟩
    have hm' : (p^k) • ((a*m) • x) ∈ U := by
      rw [mul_smul]
      exact U.nsmul_mem (U.nsmul_mem hx a) (p^k)
    exact had ⟨_,hm'⟩
  have hh : ∀ x, ParameterLimit (K := L) p (A.parameterValues D) (π x) (f x) :=
    fun x => parameterLimit_project p π j (E.parameterValues C) (A.parameterValues D)
      hadapt x (log x) (hnorm x)
  obtain ⟨r,hr,hlim⟩ := parameterLimit_descend p π hπ f (A.parameterValues D) hh
  refine ⟨r,hlim,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hπ y
  rw [hr]
  exact (hind x hy).comp j j.injective

#print axioms abelian_of_bost_universal
end Q484.Geometry


