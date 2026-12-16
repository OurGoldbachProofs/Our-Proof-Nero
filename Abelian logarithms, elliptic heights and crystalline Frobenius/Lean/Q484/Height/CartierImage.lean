import Q484.Height.CartierCoordinates
import Q484.Height.EllipticImage

namespace Q484.Height

variable {I Γ L E A : Type} [LinearOrder I] [Fintype I] [Group Γ] [Field L]
  [CharZero L] [IsAlgClosed L] [AddCommGroup E] [AddCommGroup A]
  [DistribMulAction Γ E] [DistribMulAction Γ A] [DistribMulAction Γ (Additive Lˣ)]
  (N : ℕ) [Fact N.Prime]

def pureAt {X : Type} [AddCommGroup X] {J : Type} (j : J) :
    killedBy N (J → X) →+ killedBy N X where
  toFun y := ⟨y.val j,congrFun (show N • y.val = 0 from y.property) j⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Fan–Wan, Lemma 6.1, duality step. The input is the Cartier pairing
of the character pushout against the dual marked elliptic group. Its
restrictions are the Weil pairing and the negative torus character. -/
theorem cartier_image
    (i : (PairIndex I → Additive Lˣ) →+ E) (p : E →+ (I → A))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (root : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (basis : killedBy N A ≃+ (ZMod N × ZMod N))
    (R : E) (P q : I → A) (proj : p R = P) (hq : ∀ j, N • q j = P j)
    (fixed : ∀ g : Γ, g • R = R) (base : ∀ j, ∀ g : Γ, g • P j = P j)
    (n : ℤ) (hn : (n : ZMod N) ≠ 0) (ht : (2 : ZMod N) ≠ 0)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (alt : ∀ v, e v v = 0) (perfect : ∀ v, (∀ w, e v w = 0) → v = 0)
    (weil : ∀ (g : Γ) v w, torsionTranslate N g (e v w) =
      e (torsionTranslate N g v) (torsionTranslate N g w))
    (pair : ∀ j : PairIndex I,
      killedBy N E →+ (MarkedDivision N (P j.val.2) → killedBy N (Additive Lˣ)))
    (add : ∀ j y, ∀ a b : DivisionRep N (P j.val.2),
      pair j y (Quotient.mk _ (addDivisionRep N (P j.val.2) a b)) =
        pair j y (Quotient.mk _ a) + pair j y (Quotient.mk _ b))
    (restrict : ∀ j y t, pair j y (dualPureClass N (P j.val.2) t) =
      e (pureAt N j.val.1 (torsionProjection N p y)) t)
    (toric : ∀ j z, pair j (torsionProjection N i z)
      (dualLiftClass N (P j.val.2) (q j.val.2) (hq j.val.2)) = -pureAt N j z)
    (equiv : ∀ (g : Γ) j y d, pair j (torsionTranslate N g y)
      (markedTranslate N (P j.val.2) (base j.val.2) g d) = torsionTranslate N g (pair j y d))
    (pure : ∀ (g : Γ) (y : A), N • y = 0 → g • y = y)
    (u : Γ → I → ZMod N × ZMod N) (kummer : Function.Surjective u)
    (diff : ∀ g j, g • q j - q j = (basis.symm (u g j)).val) :
    ∃ (Q : E) (b : killedBy N E ≃+ TorsionCoords I N)
      (hs : N • (n • Q) = n • R) (fixed' : ∀ g : Γ, g • (n • R) = n • R),
      N • Q = R ∧ p Q = q ∧
      (∀ y, (b y).1 = coordinateKilledBy N I basis (torsionProjection N p y)) ∧
      (∀ z, b (torsionProjection N i z) = (0,coordinateKilledBy N (PairIndex I) root z)) ∧
      ∀ (v : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N), ∃ g : Γ,
        ∀ y, withPureCopies (markedInBasis N (n • R) fixed'
          (mOneBasis N (n • R) (n • Q) hs b)) g y =
          heisenberg (root (e (basis.symm (1,0)) (basis.symm (0,1)))) (n : ZMod N) v c y := by
  let pr := fun j : PairIndex I => (pureAt N j.val.1).comp (torsionProjection N p)
  let F := fun j : PairIndex I =>
    cartierCoordinates N root basis e (pr j) (P j.val.2) (q j.val.2) (pair j)
  refine elliptic_marked_image N i p hi hp exactness comm root basis R q ?_ fixed n hn ht
    (weilTransfer N root basis e) (weilTransfer_alt N root basis e alt)
    (weilTransfer_perfect N root basis e perfect) F ?_ ?_ pure u kummer diff ?_
  · rw [proj]
    exact funext hq
  · intro j y w
    exact dualEvaluation_pure N root basis e (pr j) (fibreValue N _ (pair j))
      (q j.val.2) y w
  · intro j z
    unfold F cartierCoordinates
    rw [dualEvaluation_mark,fibreValue_apply N _ _ _ _ (hq j.val.2),toric,map_neg]
    rfl
  · intro g j y
    exact cartierCoordinates_action N root basis e (pr j) (P j.val.2) (q j.val.2)
      (pair j) (hq j.val.2) (base j.val.2) (fun a v => Subtype.ext (pure a _ v.property))
      perfect weil (add j) (restrict j) y (torsionTranslate N g y) g
      (u g j.val.2) (diff g j.val.2) (equiv g j y)

end Q484.Height
