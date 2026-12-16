import Q484.Height.VectorTorsion

namespace Q484.Height

variable {T E A : Type*} [AddCommGroup T] [AddCommGroup E] [AddCommGroup A]
  (N : ℕ) (i : T →+ E) (p : E →+ A)

/-- Exactness on geometric torsion of a semiabelian extension.
Multiplication on the torus is only required to be surjective. -/
theorem toric_torsion_exact (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (divides : Function.Surjective (fun z : T => N • z)) :
    Function.Injective (torsionProjection N i) ∧
    Function.Surjective (torsionProjection N p) ∧
    ∀ y, torsionProjection N p y = 0 ↔ ∃ z, torsionProjection N i z = y := by
  have hz (z) : p (i z) = 0 := (exactness _).mpr ⟨z,rfl⟩
  refine ⟨fun x y h => Subtype.ext (hi (congrArg Subtype.val h)),?_,?_⟩
  · intro a
    obtain ⟨y,hy⟩ := hp a.val
    obtain ⟨t,ht⟩ := (exactness (N • y)).mp (by
      rw [map_nsmul,hy]
      exact a.property)
    obtain ⟨z,hz'⟩ := divides t
    change N • z = t at hz'
    refine ⟨⟨y - i z,?_⟩,?_⟩
    · change N • (y - i z) = 0
      rw [smul_sub,← map_nsmul,hz',ht,sub_self]
    · apply Subtype.ext
      change p (y - i z) = a.val
      rw [map_sub,hz,hy,sub_zero]
  · intro y
    constructor
    · intro h
      have h' : p y.val = 0 := congrArg Subtype.val h
      obtain ⟨z,hz'⟩ := (exactness _).mp h'
      refine ⟨⟨z,?_⟩,Subtype.ext hz'⟩
      change N • z = 0
      apply hi
      rw [map_nsmul,hz',map_zero]
      exact y.property
    · rintro ⟨z,rfl⟩
      exact Subtype.ext (hz z.val)

end Q484.Height
