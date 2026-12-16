import Q484.JointCrystal.CurveBoxSection

namespace Q484.JointCrystal
open Q484.Height

variable {E E' A A' : Type} [AddCommGroup E] [AddCommGroup E']
    [AddCommGroup A] [AddCommGroup A']
    (N : ℕ) (j : E →+ E') (hj : Function.Injective j)

include hj in
theorem curveBoxPlaceOnto {C : Type} [AddCommGroup C] [Finite C]
    (b : killedBy N E ≃+ C) (c : killedBy N E' ≃+ C) :
    Function.Surjective (torsionProjection N j) := by
  have inj : Function.Injective (torsionProjection N j) :=
    fun _ _ h => Subtype.ext (hj (congrArg Subtype.val h))
  have sur := Finite.surjective_of_injective
    (c.injective.comp (inj.comp b.symm.injective))
  intro y
  obtain ⟨x,hx⟩ := sur (c y)
  exact ⟨b.symm x,c.injective hx⟩

variable (onto : Function.Surjective (torsionProjection N j))

include hj onto in
theorem curveBoxDivisionDescent (P Q : E) (hQ : N • Q = P)
    (R' : E') (hR' : N • R' = j P) :
    ∃ R : E, N • R = P ∧ j R = R' := by
  have hz : N • (R' - j Q) = 0 := by
    rw [smul_sub,hR',← map_nsmul,hQ,sub_self]
  obtain ⟨z,hz'⟩ := onto ⟨R' - j Q,hz⟩
  have he : j (z.val + Q) = R' := by
    rw [map_add,show j z.val = R' - j Q from congrArg Subtype.val hz',sub_add_cancel]
  exact ⟨z.val + Q,hj (by rw [map_nsmul,he,hR']),he⟩

include hj onto in
theorem curveBoxPlaceDescent
    (a : A →+ A') (ha : Function.Injective a)
    (p : E →+ A) (p' : E' →+ A') (sq : ∀ x, p' (j x) = a (p x))
    (s' : killedBy N A' →+ killedBy N E')
    (hs' : ∀ y, torsionProjection N p' (s' y) = y)
    (P Q : E) (hQ : N • Q = P) (R' : E') (hR' : N • R' = j P) :
    ∃ s : killedBy N A →+ killedBy N E,
      (∀ y, torsionProjection N p (s y) = y) ∧
      (∀ y, torsionProjection N j (s y) = s' (torsionProjection N a y)) ∧
      ∃ R : E, N • R = P ∧ j R = R' := by
  have inj : Function.Injective (torsionProjection N j) :=
    fun _ _ h => Subtype.ext (hj (congrArg Subtype.val h))
  let e := AddEquiv.ofBijective (torsionProjection N j) ⟨inj,onto⟩
  let s := e.symm.toAddMonoidHom.comp (s'.comp (torsionProjection N a))
  have hs (y) : torsionProjection N j (s y) = s' (torsionProjection N a y) :=
    e.apply_symm_apply _
  refine ⟨s,?_,hs,curveBoxDivisionDescent N j hj onto P Q hQ R' hR'⟩
  intro y
  apply Subtype.ext
  apply ha
  change a (p (s y).val) = a y.val
  rw [← sq,show j (s y).val = (s' (torsionProjection N a y)).val from congrArg Subtype.val (hs y)]
  exact congrArg Subtype.val (hs' (torsionProjection N a y))

end Q484.JointCrystal
