import Q484.Corners.JetBoxes
import Q484.Smooth.RegisterRecur

namespace Q484.Smooth
open Q484.Corners
noncomputable section

variable {α β G W A Λ : Type} {d N k n J : ℕ} [NeZero N]

def registerSplit (N : ℕ) (pick : Fin k ⊕ W ≃ Fin n) :
    ((W → Fin N) × (Fin k → Fin N)) ≃ (Fin n → Fin N) where
  toFun x i := Sum.elim x.2 x.1 (pick.symm i)
  invFun f := (fun j => f (pick (.inr j)), fun i => f (pick (.inl i)))
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp
  right_inv f := by
    funext i
    obtain ⟨j,rfl⟩ := pick.surjective i
    cases j <;> simp

variable (q : α × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (e : Fin n ≃ α × β × Fin d) (pick : Fin k ⊕ W ≃ Fin n)

def globalRegister (J : ℕ) :
    (((α × β → JetIndex d J) × (W → Fin N)) × (Fin k → Fin N)) ≃
      (α × β → JetIndex d J × G) :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl _).prodCongr (registerSplit N pick)).trans (jetBoxEquiv q hq e J))

def globalRegisterColumns (A Λ : Type) (J : ℕ) :
    (((A × Λ) × ((α × β → JetIndex d J) × (W → Fin N))) × (Fin k → Fin N)) ≃
      (A × (Λ × (α × β → JetIndex d J × G))) :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl _).prodCongr (globalRegister q hq e pick J)).trans (Equiv.prodAssoc _ _ _))

theorem globalRegister_active
    (x : ((α × β → JetIndex d J) × (W → Fin N)) × (Fin k → Fin N)) (i : Fin k) :
    fullJetLift q (globalRegister q hq e pick J x) (e (pick (.inl i))) =
      jetOrigin N e x.1.1 (pick (.inl i)) + registerLift x i := by
  change fullJetLift q (jetBoxEquiv q hq e J
    (x.1.1, registerSplit N pick (x.1.2,x.2))) (e (pick (.inl i))) = _
  rw [jetBox_lift]
  simp [boxPosition,registerSplit,registerLift]

theorem globalRegister_fixed
    (x : ((α × β → JetIndex d J) × (W → Fin N)) × (Fin k → Fin N)) (j : W) :
    fullJetLift q (globalRegister q hq e pick J x) (e (pick (.inr j))) =
      jetOrigin N e x.1.1 (pick (.inr j)) + (x.1.2 j).val := by
  change fullJetLift q (jetBoxEquiv q hq e J
    (x.1.1, registerSplit N pick (x.1.2,x.2))) (e (pick (.inr j))) = _
  rw [jetBox_lift]
  simp [boxPosition,registerSplit]

end
end Q484.Smooth

