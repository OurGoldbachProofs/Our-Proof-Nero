import Q484.Geometry.SmoothChart
import Q484.Geometry.UniversalQuotient
import Q484.Geometry.Lift

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension

attribute [local instance] ambientTopology

theorem chart_quotient {K L : Type} [Field K] [IsAlgClosed K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) (p : ℕ)
    {g : ℕ} (D : A.parameters (Fin g)) (hd : A.goodParameters D)
    (coverOpen : ∀ H : AddSubgroup (E.ambientPoints L), IsOpen (H : Set (E.ambientPoints L)) →
      ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ m • restrictPoints E.total (fieldPointArrow K L) x ∈ H)
    (basis : ∀ W ∈ 𝓝 (0 : E.ambientPoints L), ∃ H : AddSubgroup (E.ambientPoints L),
      IsOpen (H : Set (E.ambientPoints L)) ∧ (H : Set (E.ambientPoints L)) ⊆ W)
    (H : ∀ (n : ℕ) (C : E.parameters (Fin n)), E.goodParameters C →
      ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
          AlgebraicIndependent K (log x)) :
    ∃ log : A.points →+ (Fin g → L), A.normalizedLog p D log ∧
      ∀ x : A.points, A.cyclicDense x → AlgebraicIndependent K (log x) := by
  have hπ : Function.Surjective (E.project (fieldSource K)) := E.project_surjective (L := K) (𝟙 (Spec (.of K)))
  obtain ⟨n,C,j,h,hc,hpull⟩ := E.adapted_chart D hd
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
  obtain ⟨B,ho,hs⟩ := basis W (hw.mem_nhds hz)
  let U := B.comap i
  have hu' : ∀ y : U, pointSupport E.total (y : E.points).toMul ∈ C.U :=
    fun y => (hpoint y).mp (hs y.property)
  have cover : ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ m • x ∈ U := by
    intro x
    obtain ⟨m,hm,hx⟩ := coverOpen B ho x
    refine ⟨m,hm,?_⟩
    change i (m • x) ∈ B
    rw [map_nsmul]
    exact hx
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

end Q484.Geometry.VectorExtension


