import Mathlib

namespace Q484.Curve

theorem simpleAmplification (S U : Type*) [Ring S] [Algebra ℚ S] [FiniteDimensional ℚ S]
    [IsSimpleRing S] [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [Module S U] [IsScalarTower ℚ S U] :
    ∃ t b : ℕ, 0 < t ∧ Nonempty (Module.Basis (Fin b) S (Fin t → U)) := by
  classical
  letI : IsArtinianRing S := IsArtinianRing.of_finite ℚ S
  letI : Module.Finite S U := Module.Finite.of_restrictScalars_finite ℚ S U
  have h := IsSimpleRing.isIsotypic S S
  obtain ⟨t,ht,I,hI,⟨e⟩⟩ := h.linearEquiv_fun
  have hU : IsIsotypicOfType S U I := by
    intro N hN
    obtain ⟨J,⟨f⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule S N
    letI : IsSimpleModule S J := IsSimpleModule.congr f.symm
    exact ⟨f.trans (h I J).some⟩
  obtain ⟨b,⟨g⟩⟩ := hU.linearEquiv_fun
  let flip : (Fin b → Fin t → I) ≃ₗ[S] (Fin t → Fin b → I) := {
    toFun := fun x i j => x j i
    invFun := fun x j i => x i j
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let f : (Fin b → S) ≃ₗ[S] (Fin t → U) :=
    (LinearEquiv.piCongrRight fun _ => e).trans
      (flip.trans (LinearEquiv.piCongrRight fun _ => g.symm))
  exact ⟨t,b,Nat.pos_of_ne_zero ht.out,⟨(Pi.basisFun S (Fin b)).map f⟩⟩

end Q484.Curve
