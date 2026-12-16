import Q484.Geometry.UniversalStatement

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety
noncomputable section
variable {K : Type} [Field K] (A : AbelianVariety K)

/-- The identity projection, viewed as an extension by the zero vector group. -/
abbrev trivialExtension : VectorExtension A where
  total := A.variety
  projection := 𝟙 A.variety
  smooth := by change Smooth (𝟙 A.variety.left); infer_instance
  onto := by change Surjective (𝟙 A.variety.left); infer_instance
  degree := 0
  kernel _ := 0
  natural f _ := map_zero (restrictPoints A.variety f)
  faithful _ := fun _ _ _ => Subsingleton.elim _ _
  additive _ x y := by simp only [Category.comp_id]; rfl
  exactness T x := by
    rw [Category.comp_id]
    constructor
    · intro hx
      exact ⟨0, hx.symm⟩
    · rintro ⟨v, rfl⟩
      rfl

variable {ρ : Type} [Fintype ρ]

theorem trivial_goodParameters (D : A.parameters ρ) (hd : A.goodParameters D) :
    A.trivialExtension.goodParameters D := hd

theorem trivial_normalizedLog {L : Type} [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] (p : ℕ) (D : A.parameters ρ) (f : A.points →+ (ρ → L))
    (hf : A.trivialExtension.normalizedLog p D f) : A.normalizedLog p D f := hf

end
end Q484.Geometry.AbelianVariety
