import Q484.Height.SectionValue
import Q484.Height.CharacterPull

namespace Q484.Height

variable {I Γ M E A : Type} [LinearOrder I] [Group Γ] [AddCommGroup M]
  [AddCommGroup E] [AddCommGroup A]
  [DistribMulAction Γ E] [DistribMulAction Γ A] [DistribMulAction Γ M]
  (N : ℕ) (P : I → A) (H : PairIndex I → Type) [∀ j, AddCommGroup (H j)]
  (f : ∀ j, E →+ H j)

/-- Construct the pairing from the individual torsion sections, and pull it
back to the given extension through the character maps. -/
theorem sectionCharacter [∀ j, DistribMulAction Γ (H j)]
    (i : (PairIndex I → M) →+ E) (p : E →+ (I → A))
    (ι : ∀ j, M →+ H j) (π : ∀ j, H j →+ A)
    (q : I → A) (hq : ∀ j, N • q j = P j)
    (base : ∀ j, ∀ g : Γ, g • P j = P j)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N M))
    (proj : ∀ j y, π j (f j y) = p y j.val.1)
    (tor : ∀ j z, f j (i z) = ι j (z j))
    (act : ∀ (g : Γ) j y, f j (g • y) = g • f j y)
    (inj : ∀ j, Function.Injective (ι j))
    (exactness : ∀ j y, π j y = 0 ↔ ∃ z, ι j z = y)
    (s : ∀ j, killedBy N A →+ killedBy N (H j))
    (split : ∀ j a, torsionProjection N (π j) (s j a) = a)
    (hi : ∀ (g : Γ) j z, ι j (g • z) = g • ι j z)
    (hp : ∀ (g : Γ) j y, π j (g • y) = g • π j y)
    (weil : ∀ (g : Γ) a b, torsionTranslate N g (e a b) =
      e (torsionTranslate N g a) (torsionTranslate N g b))
    (transport : ∀ (g : Γ) j a, torsionTranslate N g (s j a) -
      s j (torsionTranslate N g a) = torsionProjection N (ι j)
        (e (torsionTranslate N g a)
          (divisionJump N (P j.val.2) (q j.val.2) (hq j.val.2) (base j.val.2) g))) :
    ∃ pair : ∀ j : PairIndex I, killedBy N E →+
      (MarkedDivision N (P j.val.2) → killedBy N M),
    (∀ j y, ∀ a b : DivisionRep N (P j.val.2),
      pair j y (Quotient.mk _ (addDivisionRep N (P j.val.2) a b)) =
        pair j y (Quotient.mk _ a) + pair j y (Quotient.mk _ b)) ∧
    (∀ j y t, pair j y (dualPureClass N (P j.val.2) t) =
      e (pureAt N j.val.1 (torsionProjection N p y)) t) ∧
    (∀ j z, pair j (torsionProjection N i z)
      (dualLiftClass N (P j.val.2) (q j.val.2) (hq j.val.2)) = -pureAt N j z) ∧
    (∀ (g : Γ) j y d, pair j (torsionTranslate N g y)
      (markedTranslate N (P j.val.2) (base j.val.2) g d) = torsionTranslate N g (pair j y d)) := by
  let z := fun j => sectionValue N (ι j) (π j) (inj j)
    (fun y => (exactness j y).mp) (s j) (split j)
  let β := fun j : PairIndex I =>
    sectionPair N (P j.val.2) (q j.val.2) (hq j.val.2) (π j) e (z j)
  refine ⟨characterPull N P H f β, characterPull_laws N P H f β i p ι π q hq base e
    proj tor act ?_ ?_ ?_ ?_⟩
  · intro j y a b
    exact sectionPair_add N _ _ (hq j.val.2) (π j) e (z j) y a b
  · intro j y t
    exact sectionPair_pure N _ _ (hq j.val.2) (π j) e (z j) y t
  · intro j w
    change sectionPair N _ _ (hq j.val.2) (π j) e (z j) _ _ = _
    rw [sectionPair_lift]
    exact congrArg Neg.neg (sectionValue_kernel N (ι j) (π j) (inj j)
      (fun y => (exactness j y).mp) (s j) (split j)
      (fun u => (exactness j _).mpr ⟨u,rfl⟩) w)
  · intro g j y d
    exact sectionPair_equivariant N _ _ (hq j.val.2) (base j.val.2) (π j) e (z j)
      (fun a => hp a j) weil
      (sectionValue_shift N (ι j) (π j) (inj j) (fun t => (exactness j t).mp)
        (s j) (split j) _ _ (hq j.val.2) (base j.val.2) e
        (fun a => hi a j) (fun a => hp a j) (fun a => transport a j)) g y d

end Q484.Height
