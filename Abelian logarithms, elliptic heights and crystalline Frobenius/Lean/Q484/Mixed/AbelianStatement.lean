import Q484.Mixed.Statement
import Q484.Geometry.GlobalCover
import Q484.Geometry.Bost

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry
attribute [local instance] VectorExtension.ambientTopology

set_option maxHeartbeats 1200000 in
theorem mixedAbelian_of_extensions
    (extensions : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (A : AbelianVariety K), ∃ E : VectorExtension A, E.universal)
    (universal : allPlacesMixedLogarithm) : allPlacesMixedAbelianLogarithm := by
  intro K _ _ _ _ p _ L _ _ _ _ _ _ dense A g D hd
  obtain ⟨E,hu⟩ := extensions K A
  obtain ⟨hπ,H⟩ := universal K p L dense A E hu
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
  obtain ⟨B,ho,hs⟩ := E.regular_open_subgroup_basis p L C hc W (hw.mem_nhds hz)
  let U := B.comap i
  have hu' : ∀ y : U, pointSupport E.total (y : E.points).toMul ∈ C.U :=
    fun y => (hpoint y).mp (hs y.property)
  have cover : ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ m • x ∈ U := by
    intro x
    obtain ⟨m,hm,hx⟩ := E.cover_open_subgroup p B ho x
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
  intro T _ u hu' a ha l hl
  let e : Fin g ⊕ T → Fin n ⊕ T := Sum.map j id
  have hinj : Function.Injective e := by
    intro s t he
    cases s <;> cases t <;> simp [e, j.injective.eq_iff] at he ⊢
    all_goals exact he
  have eq : Sum.elim (f x) (fun i => (l (a i)).toAdd) =
      Sum.elim (log x) (fun i => (l (a i)).toAdd) ∘ e := by
    funext z
    cases z <;> rfl
  rw [eq]
  exact (hind x hy T u hu' a ha l hl).comp e hinj

theorem mixedAbelianLogarithm_of_universal
    (classification : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (A : AbelianVariety K), VectorExtension.BostClassification A)
    (universal : allPlacesMixedLogarithm) : allPlacesMixedAbelianLogarithm := by
  refine mixedAbelian_of_extensions ?_ universal
  intro K _ _ _ _ A
  exact VectorExtension.exists_universal_of_classification (classification K A)

end Q484.Mixed
