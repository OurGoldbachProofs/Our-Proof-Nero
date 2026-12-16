import Q484.Height.MarkedRepresentation
import Q484.Height.MOneImage

namespace Q484.Height
open Q484.Crystal Matrix

variable {E A V Γ X : Type} [AddCommGroup E] [AddCommGroup A] [AddCommGroup V]
  [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ A]
  (N : ℕ) (P : E) (fixed : ∀ g : Γ, g • P = P)

def markedInBasis (b : MarkedDivision N P ≃ X) : Γ →* Equiv.Perm X where
  toFun g := b.symm.trans ((markedRepresentation N P fixed g).trans b)
  map_one' := by
    apply Equiv.ext
    intro x
    change b (markedTranslate N P fixed 1 (b.symm x)) = x
    rw [markedTranslate_one,b.apply_symm_apply]
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change b (markedTranslate N P fixed (g*h) (b.symm x)) =
      b (markedTranslate N P fixed g (b.symm (b (markedTranslate N P fixed h (b.symm x)))))
    rw [b.symm_apply_apply,markedTranslate_mul]

theorem markedInBasis_vector (i : V →+ E) (p : E →+ A) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : ∀ z, p z = 0 ↔ ∃ v, i v = z)
    (hN : Function.Bijective (fun v : V => N • v)) (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (b : MarkedDivision N (p P) ≃ X) :
    markedInBasis N P fixed ((vectorMarkedEquiv N i p hi hp hex hN P).trans b) =
      markedInBasis N (p P) (fun a => (comm a P).symm.trans (congrArg p (fixed a))) b := by
  apply MonoidHom.ext
  intro g
  apply Equiv.ext
  intro x
  let f := vectorMarkedEquiv N i p hi hp hex hN P
  change b (f (markedTranslate N P fixed g (f.symm (b.symm x)))) =
    b (markedTranslate N (p P) (fun a => (comm a P).symm.trans (congrArg p (fixed a))) g
      (b.symm x))
  dsimp only [f]
  rw [vectorMarkedEquiv_equivariant N i p hi hp hex hN P comm fixed g,
    Equiv.apply_symm_apply]

end Q484.Height
