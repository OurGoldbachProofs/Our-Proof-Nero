import Q484.Geometry.Adapted
import Q484.Geometry.AmbientCoord
import Q484.Geometry.Trivial

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical

namespace Q484.Geometry.VectorExtension

attribute [local instance] ambientTopology

variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {δ ρ : Type}
    [Fintype δ] [Fintype ρ] (C : E.parameters δ) (D : A.parameters ρ) (j : ρ ↪ δ)
    (h : C.U ≤ E.projection.left ⁻¹ᵁ D.U)
    (hpull : ∀ i, C.coord (j i) = E.projection.left.appLE D.U C.U h (D.coord i))

include hpull in
theorem ambientCoord_project_of_mem (x : E.ambientPoints L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
    E.ambientCoord C x ∘ j = A.trivialExtension.ambientCoord D
      (E.project (Over.mk (fieldSpecMap K L)) x) := by
  have hy : (E.project (Over.mk (fieldSpecMap K L)) x).toMul.left
      (⊥ : PrimeSpectrum L) ∈ D.U := h hx
  funext i
  unfold Function.comp ambientCoord
  rw [dite_eq_left hx, dite_eq_left hy]
  unfold RegularChart.eval
  rw [hpull i]
  exact sectionValue_pullLE E.projection.left D.U C.U h (D.coord i) x.toMul.left hx

include hpull in
theorem ambientCoord_project :
    ∀ᶠ x in 𝓝 (0 : E.ambientPoints L), E.ambientCoord C x ∘ j =
      A.trivialExtension.ambientCoord D (E.project (Over.mk (fieldSpecMap K L)) x) := by
  let W := {x : E.ambientPoints L | x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U}
  have hw : IsOpen W := fieldPoint_domain_open (A := E.total) (L := L) C.U
  have hz : (0 : E.ambientPoints L) ∈ W := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow K L))]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  filter_upwards [hw.mem_nhds hz] with x hx
  exact E.ambientCoord_project_of_mem C D j h hpull x hx

end Q484.Geometry.VectorExtension
