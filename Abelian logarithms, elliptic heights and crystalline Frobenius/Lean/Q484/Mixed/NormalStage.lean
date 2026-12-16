import Q484.Mixed.FiniteDescent
import Q484.Mixed.TowerCompose
import Q484.Mixed.FiniteJoin
import Q484.Mixed.RootsFinite
import Q484.Mixed.VectorTower

open Q484.Geometry Q484.Readout CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem finite_family_descent {I : Type} [Finite I] (X : Over (Spec (.of K))) [GrpObj X]
    [LocallyOfFiniteType X.hom] (y : I → schemePoints X (Over.mk (fieldSpecMap K L))) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∀ i, ∃ x, towerPoints K F L X x = y i := by
  choose E hE he using fun i => finiteDescent K L X (y i)
  letI : ∀ i, FiniteDimensional K (E i) := hE
  obtain ⟨F, hf, h⟩ := finite_join_exists E
  exact ⟨F, hf, fun i => towerPoints_mono (h i) X (he i)⟩

theorem normal_stage {A : AbelianVariety K} (E : VectorExtension A) (T : Type)
    [Finite T] (N : ℕ) (hN : 0 < N) (Q : vectorPoints E T L)
    [Finite {y : schemePoints E.total (Over.mk (fieldSpecMap K L)) // N • y = 0}] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ Normal K F ∧
      (∃ x, vectorTower E T F L x = Q) ∧
      (∀ y, N • y = 0 → ∃ x, towerPoints K F L E.total x = y) ∧
      (∀ z : Lˣ, z ^ N = 1 → ∃ u : Fˣ, Units.map (algebraMap F L).toMonoidHom u = z) := by
  let Y := schemePoints E.total (Over.mk (fieldSpecMap K L))
  let family : Option {y : Y // N • y = 0} → Y := fun j =>
    j.elim Q.1 (fun y => y.val)
  obtain ⟨D, hd, desc⟩ := finite_family_descent E.total family
  obtain ⟨F, hf, hn, hdf, ha, hμ⟩ := exists_normal_roots K Q.2.toMul N hN D
  refine ⟨F, hf, hn, ?_, fun y hy =>
    towerPoints_mono hdf E.total (desc (some ⟨y, hy⟩)), hμ⟩
  obtain ⟨x, hx⟩ := towerPoints_mono hdf E.total (desc none)
  have units (i : T) : ∃ u : Fˣ,
      Units.map (algebraMap F L).toMonoidHom u = Q.2.toMul i := by
    have nz : (⟨Q.2.toMul i, ha i⟩ : F) ≠ 0 := by
      intro he
      exact (Q.2.toMul i).ne_zero (congrArg Subtype.val he)
    exact ⟨Units.mk0 _ nz, Units.ext rfl⟩
  choose u hu using units
  exact ⟨(x, Additive.ofMul u), Prod.ext hx (Additive.toMul.injective (funext hu))⟩

end Q484.Mixed

