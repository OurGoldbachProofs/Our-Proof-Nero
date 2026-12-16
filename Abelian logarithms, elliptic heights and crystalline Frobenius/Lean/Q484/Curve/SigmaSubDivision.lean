import Q484.Rank.FiniteInverse

namespace Q484.Curve

variable {E : Type*} [Ring E] [Algebra ℚ E] [fin : FiniteDimensional ℚ E]
include fin

theorem sigmaSubUnit (S : Subalgebra ℚ E) (h : ∀ u : E, u ≠ 0 → IsUnit u)
    (x : S) (hx : x ≠ 0) : IsUnit x := by
  have unit := h x (fun hz => hx (Subtype.ext hz))
  let L := LinearMap.mul ℚ S x
  have hi : Function.Injective L := by
    intro y z he
    apply Subtype.ext
    exact unit.mul_left_cancel (show (x : E) * (y : E) = (x : E) * (z : E) from
      congrArg Subtype.val he)
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
  change x * y = 1 at hy
  refine ⟨⟨x,y,hy,?_⟩,rfl⟩
  apply hi
  change x * (y * x) = x * 1
  rw [← mul_assoc,hy,one_mul,mul_one]

noncomputable abbrev sigmaSubDivision [Nontrivial E] (S : Subalgebra ℚ E)
    (h : ∀ u : E, u ≠ 0 → IsUnit u) : DivisionRing S :=
  DivisionRing.ofIsUnitOrEqZero fun x => or_iff_not_imp_right.mpr (sigmaSubUnit S h x)

end Q484.Curve
