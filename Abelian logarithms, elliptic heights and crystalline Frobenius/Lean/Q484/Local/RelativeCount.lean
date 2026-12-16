import Q484.Local.GeometricIntersection
import Q484.Local.RelativeIncidence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem relativeCount {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    {E : Over (Spec (.of K))} (j : E ⟶ A.variety)
    (s : Spec (.of L) ⟶ Spec (.of K)) (g : ℕ) {C N : ℕ}
    (h : geometricIntersectionAt A j s g C N)
    {Lab Fac Tor : Type} [Fintype Tor] [DecidableEq Tor]
    (label : Fac → Tor → (Over.mk s ⟶ A.variety))
    (inj : ∀ a, Function.Injective (label a))
    (torsion : ∀ a t, label a t ^ N = 1) :
    ∀ S : Finset Lab, S.card = g+1 → ∀ a,
      (relativeSchemeLoci s j label g S a).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))) := by
  obtain ⟨points, includePoints, bound⟩ := h.2
  apply relativeSchemeLoci_count
  intro a
  let f : (Fin (g+1) → Tor) → Fin (g+1) → (Over.mk s ⟶ A.variety) :=
    fun t i => label a (t i)
  have hi : Function.Injective f := by
    intro t t' he
    funext i
    exact inj a (congrFun he i)
  rw [← Finset.card_image_of_injective _ hi]
  refine (Finset.card_le_card ?_).trans bound
  intro u hu
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
  exact includePoints (f t) (fun i => torsion a (t i)) (Finset.mem_filter.mp ht).2

end Q484.Local
