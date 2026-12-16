import Q484.Rank.TangentDescent
import Q484.Geometry.Galois

namespace Q484.Rank
open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] rationalPointModule

variable (A : AbelianVariety ℚ) (K E : Type) [Field K] [Algebra ℚ K] [Field E] [Algebra ℚ E]

/-- The same rational scheme morphism realizes the original action over K
and the chosen action over any other extension E. -/
noncomputable def chosenEnd (s : endRing A K) : AddMonoid.End (A.pointsOver E) := by
  letI : IsMonHom (Classical.choose s.property) := (Classical.choose_spec s.property).1
  exact mapFieldPoints (L := E) (Classical.choose s.property)

theorem chosenEnd_extend (s : endRing A K) (x : A.points) :
    chosenEnd A K E s (A.extend E x) = A.extend E (s • x) := by
  refine tangent_extension_on_points A s (chosenEnd A K E s) ?_ x
  exact ⟨Classical.choose s.property, (Classical.choose_spec s.property).2, fun _ => rfl⟩

end Q484.Rank
