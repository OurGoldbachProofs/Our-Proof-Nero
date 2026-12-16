import Q484.Geometry.PullChart
import Q484.Geometry.UniversalStatement

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry

variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]

theorem sectionValue_pullLE {X Y : Scheme.{0}} (f : Y ⟶ X)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) (x : Spec (.of K) ⟶ Y) (hx : x (⊥ : PrimeSpectrum K) ∈ V) :
    sectionValue V (f.appLE U V h s) x hx = sectionValue U s (x ≫ f) (h hx) := by
  have he : ⊤ ≤ x ⁻¹ᵁ V := by
    intro y _
    change x y ∈ V
    have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
    rw [hy]
    exact hx
  exact congrArg (fun g : Γ(X, U) ⟶ Γ(Spec (.of K), ⊤) =>
    (Scheme.ΓSpecIso (.of K)).hom (g s)) (Scheme.Hom.appLE_comp_appLE x f U V ⊤ h he)

namespace VectorExtension
variable {A : AbelianVariety K} (E : VectorExtension A) {δ ρ : Type}
  [Fintype δ] [Fintype ρ]

/-- For the subgroup used in ChartGrids, the projected parameters can be
restricted to any smaller neighbourhood containing the subgroup. -/
theorem adapted_of_pull (C : E.parameters δ) (D : A.parameters ρ) (j : ρ ↪ δ)
    (U : AddSubgroup E.points) (h : C.U ≤ E.projection.left ⁻¹ᵁ D.U)
    (hc : ∀ i, C.coord (j i) = E.projection.left.appLE D.U C.U h (D.coord i))
    (hu : ∀ y : U, pointSupport E.total (y : E.points).toMul ∈ C.U) :
    ∀ y : U, (E.parameterValues (L := L) C y) ∘ j =
      A.parameterValues D (E.project (fieldSource K) y) := by
  intro y
  have hy : pointSupport A.variety (E.project (fieldSource K) y).toMul ∈ D.U := h (hu y)
  funext i
  unfold Function.comp parameterValues AbelianVariety.parameterValues
  rw [dite_eq_left (hu y), dite_eq_left hy]
  unfold RegularChart.evalK
  rw [hc i]
  exact congrArg (algebraMap K L)
    (sectionValue_pullLE E.projection.left D.U C.U h (D.coord i)
      (y : E.points).toMul.left (hu y))

end VectorExtension
end Q484.Geometry
