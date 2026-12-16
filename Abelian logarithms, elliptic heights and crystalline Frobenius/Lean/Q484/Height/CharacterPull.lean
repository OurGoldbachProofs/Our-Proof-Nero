import Q484.Height.CartierImage

namespace Q484.Height

variable {I Γ M E A : Type} [LinearOrder I] [Group Γ] [AddCommGroup M]
  [AddCommGroup E] [AddCommGroup A]
  [DistribMulAction Γ E] [DistribMulAction Γ A] [DistribMulAction Γ M]
  (N : ℕ) (P : I → A) (H : PairIndex I → Type) [∀ j, AddCommGroup (H j)]
  (f : ∀ j, E →+ H j)
  (β : ∀ j : PairIndex I, killedBy N (H j) →+
    (MarkedDivision N (P j.val.2) → killedBy N M))

/-- Pull the Cartier pairing for a single extension back through its character map. -/
def characterPull (j : PairIndex I) : killedBy N E →+
    (MarkedDivision N (P j.val.2) → killedBy N M) :=
  (β j).comp (torsionProjection N (f j))

/-- Fan–Wan Lemma 6.1: transport the single-character Cartier laws
through maps of extensions, including the sign on the torus. -/
theorem characterPull_laws [∀ j, DistribMulAction Γ (H j)]
    (i : (PairIndex I → M) →+ E) (p : E →+ (I → A))
    (ι : ∀ j, M →+ H j) (π : ∀ j, H j →+ A)
    (q : I → A) (hq : ∀ j, N • q j = P j)
    (base : ∀ j, ∀ g : Γ, g • P j = P j)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N M))
    (proj : ∀ j y, π j (f j y) = p y j.val.1)
    (tor : ∀ j z, f j (i z) = ι j (z j))
    (act : ∀ (g : Γ) j y, f j (g • y) = g • f j y)
    (add : ∀ j y, ∀ a b : DivisionRep N (P j.val.2),
      β j y (Quotient.mk _ (addDivisionRep N (P j.val.2) a b)) =
        β j y (Quotient.mk _ a) + β j y (Quotient.mk _ b))
    (restrict : ∀ j y t, β j y (dualPureClass N (P j.val.2) t) =
      e (torsionProjection N (π j) y) t)
    (toric : ∀ j z, β j (torsionProjection N (ι j) z)
      (dualLiftClass N (P j.val.2) (q j.val.2) (hq j.val.2)) = -z)
    (equiv : ∀ (g : Γ) j y d, β j (torsionTranslate N g y)
      (markedTranslate N (P j.val.2) (base j.val.2) g d) = torsionTranslate N g (β j y d)) :
    let pair := characterPull N P H f β
    (∀ j y, ∀ a b : DivisionRep N (P j.val.2),
      pair j y (Quotient.mk _ (addDivisionRep N (P j.val.2) a b)) =
        pair j y (Quotient.mk _ a) + pair j y (Quotient.mk _ b)) ∧
    (∀ j y t, pair j y (dualPureClass N (P j.val.2) t) =
      e (pureAt N j.val.1 (torsionProjection N p y)) t) ∧
    (∀ j z, pair j (torsionProjection N i z)
      (dualLiftClass N (P j.val.2) (q j.val.2) (hq j.val.2)) = -pureAt N j z) ∧
    (∀ (g : Γ) j y d, pair j (torsionTranslate N g y)
      (markedTranslate N (P j.val.2) (base j.val.2) g d) = torsionTranslate N g (pair j y d)) := by
  dsimp only [characterPull, AddMonoidHom.comp_apply]
  refine ⟨fun j y => add j (torsionProjection N (f j) y), ?_, ?_, ?_⟩
  · intro j y t
    have h : torsionProjection N (π j) (torsionProjection N (f j) y) =
        pureAt N j.val.1 (torsionProjection N p y) := Subtype.ext (proj j y.val)
    rw [restrict, h]
  · intro j z
    have h : torsionProjection N (f j) (torsionProjection N i z) =
        torsionProjection N (ι j) (pureAt N j z) := Subtype.ext (tor j z.val)
    rw [h, toric]
  · intro g j y d
    have h : torsionProjection N (f j) (torsionTranslate N g y) =
        torsionTranslate N g (torsionProjection N (f j) y) := Subtype.ext (act g j y.val)
    rw [h, equiv]

end Q484.Height


