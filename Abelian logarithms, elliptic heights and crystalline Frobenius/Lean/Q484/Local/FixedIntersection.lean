import Q484.Local.SchemeLoci

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {K : Type} [Field K] {A E : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
  {Lab Fac Tor : Type} [Fintype Tor] [DecidableEq Tor] (j : E ⟶ A)
  (label : Fac → Tor → (fieldSource K ⟶ A)) (g : ℕ)

/-- The intersection bound on the fixed variety concerns actual torsion points.
A system of injective labels suffices, without surjectivity or Galois stability. -/
theorem fixedIntersection {N C : ℕ}
    (inj : ∀ a, Function.Injective (label a))
    (torsion : ∀ a t, label a t ^ N = 1)
    (points : Finset (Fin (g+1) → (fieldSource K ⟶ A)))
    (includePoints : ∀ u : Fin (g+1) → (fieldSource K ⟶ A), (∀ i, u i ^ N = 1) →
      pointSupport (incidencePower (Fin (g+1)) A) (Pi.lift u) ∈
        closure (Set.range (incidenceMap (Fin (g+1)) j).left) → u ∈ points)
    (bound : points.card ≤ C * N ^ (2 * (g + (g+1)*(g-1)))) :
    ∀ S : Finset Lab, S.card = g+1 → ∀ a,
      (schemeLoci j label g S a).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))) := by
  apply schemeLoci_count
  intro a
  let f : (Fin (g+1) → Tor) → Fin (g+1) → (fieldSource K ⟶ A) :=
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
