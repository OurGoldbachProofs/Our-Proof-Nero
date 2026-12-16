import Q473Plus.Volume.MarkedFrames

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    (left right : O → I) (p : I → Prop) (y : ∀ i, R i)

theorem inactive_zero {i : I} (hi : ¬ p i) (z : Fibre (cutCoord p y) i) : z = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Ideal.mem_span_singleton]
  simp [cutCoord, cutEquation, hi]

theorem active_matching {D : O → Type} [∀ o, CommRing (D o)] [∀ o, Algebra ℂ (D o)]
    (f : ∀ o, Fibre (cutCoord p y) (left o) →ₐ[ℂ] D o)
    (g : ∀ o, Fibre (cutCoord p y) (right o) →ₐ[ℂ] D o) (a : ∀ o, D o) :
    matchingSpace (cutCoord p y) left right f g a =
    matchingSpace (cutCoord p y) (fun o : active left right p => left o.val)
      (fun o => right o.val) (D := fun o => D o.val)
      (fun o => f o.val) (fun o => g o.val) (fun o => a o.val) := by
  ext s
  constructor
  · exact fun h o => h o.val
  · intro h o
    by_cases hl : p (left o)
    · by_cases hr : p (right o)
      · exact h ⟨o, hl, hr⟩
      · have hz := congrArg (g o) (inactive_zero p y hr 1)
        rw [map_one, map_zero] at hz
        exact (subsingleton_of_zero_eq_one hz.symm).elim _ _
    · have hz := congrArg (f o) (inactive_zero p y hl 1)
      rw [map_one, map_zero] at hz
      exact (subsingleton_of_zero_eq_one hz.symm).elim _ _

end Q473Plus.Volume.Cartier
