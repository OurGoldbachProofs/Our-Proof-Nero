import Q484.Height.CompositeBasis

namespace Q484.Height

variable {I E A B T : Type} [LinearOrder I] [Fintype I] [AddCommGroup E] [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup T] (N : ℕ) [NeZero N]

theorem column_finite_basis (j : E →+ A) (hj : Function.Injective j)
    (onto : Function.Surjective (torsionProjection N j))
    (i : T →+ A) (π : A →+ B) (hi : Function.Injective i) (hp : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : Function.Surjective (fun z : T => N • z))
    (torus : killedBy N T ≃+ (PairIndex I → ZMod N))
    (elliptic : killedBy N B ≃+ (I → ZMod N × ZMod N)) :
    ∃ b : killedBy N E ≃+ TorsionCoords I N,
      (∀ z, (b z).1 = elliptic (torsionProjection N π (torsionProjection N j z))) ∧
      (∀ z w, torsionProjection N j z = torsionProjection N i w → (b z).2 = torus w) := by
  obtain ⟨b,hb,ht⟩ := composite_mixed_torsion_basis N i π hi hp hex div torus elliptic
  have hin : Function.Injective (torsionProjection N j) :=
    fun _ _ eq => Subtype.ext (hj (congrArg Subtype.val eq))
  refine ⟨(AddEquiv.ofBijective (torsionProjection N j) ⟨hin,onto⟩).trans b,
    fun z => hb _,?_⟩
  intro z w h
  change (b (torsionProjection N j z)).2 = torus w
  rw [h,ht]

end Q484.Height
