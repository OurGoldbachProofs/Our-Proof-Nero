import Q484.Height.CartierImage
namespace Q484.JointCrystal
open Q484.Height
variable {I Γ L E A : Type} [LinearOrder I] [Fintype I] [Group Γ] [Field L]
  [CharZero L] [IsAlgClosed L] [AddCommGroup E] [AddCommGroup A]
  [DistribMulAction Γ E] [DistribMulAction Γ A] [DistribMulAction Γ (Additive Lˣ)]
  (N : ℕ) [Fact N.Prime]

theorem curveDuality
    (i : (PairIndex I → Additive Lˣ) →+ E) (p : E →+ (I → A))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (root : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (basis : killedBy N A ≃+ (ZMod N × ZMod N))
    (R : E) (P q : I → A) (proj : p R = P) (hq : ∀ j, N • q j = P j)
    (fixed : ∀ g : Γ, g • R = R) (base : ∀ j, ∀ g : Γ, g • P j = P j)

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
    (Q : E) (hQ : N • Q = R) (hpQ : p Q = q)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (hb : ∀ y, (b y).1 = coordinateKilledBy N I basis (torsionProjection N p y))
    (hc : ∀ z, b (torsionProjection N i z) = (0,coordinateKilledBy N (PairIndex I) root z))
    (ε : ℤ) (orient : root (e (basis.symm (1,0)) (basis.symm (0,1))) = (ε : ZMod N))
    (g : Γ) (z : killedBy N E) (j : PairIndex I)
    (x : ZMod N) (w : ZMod N × ZMod N) :
    characterPair (ε : ZMod N) j (b (torsionTranslate N g z)) x
        (w + x • (b (divisionCocycle N R Q hQ fixed g)).1 j.val.2) =
      characterPair (ε : ZMod N) j (b z) x w := by
  let pr := (pureAt N j.val.1).comp (torsionProjection N p)
  let F := cartierCoordinates N root basis e pr (P j.val.2) (q j.val.2) (pair j)
  have hpure (a : Γ) (y : I → A) (hy : N • y = 0) : a • y = y := by
    funext t
    exact pure a (y t) (congrFun hy t)
  refine characterPair_from_dual b _ j F ?_ ?_ z _ _ ?_ ?_ x w
  · intro y v
    rw [hb, ← orient]
    exact (dualEvaluation_pure N root basis e pr (fibreValue N _ (pair j))
      (q j.val.2) y v).trans (oriented_weil (weilTransfer N root basis e)
        (weilTransfer_alt N root basis e alt) _ v)
  · intro y hy
    rw [hb,map_eq_zero_iff _ (coordinateKilledBy N I basis).injective] at hy
    have divides := splitTorus_divisible (L := L) (J := PairIndex I) N
      (Fact.out : N.Prime).pos
    obtain ⟨a,rfl⟩ := ((toric_torsion_exact N i p hi hp exactness divides).2.2 y).mp hy
    rw [hc]
    unfold F cartierCoordinates
    rw [dualEvaluation_mark,fibreValue_apply N _ _ _ _ (hq j.val.2),toric,map_neg]
    rfl
  · rw [hb,hb,pure_projection N p comm hpure]
  · let u := (b (divisionCocycle N R Q hQ fixed g)).1 j.val.2
    have diff : g • q j.val.2 - q j.val.2 = (basis.symm u).val := by
      unfold u
      rw [hb]
      change _ = (basis.symm (basis (pureAt N j.val.2 (torsionProjection N p
        (divisionCocycle N R Q hQ fixed g))))).val
      rw [AddEquiv.symm_apply_apply]
      change _ = p (g • Q - Q) j.val.2
      rw [map_sub,comm,hpQ]
      rfl
    exact cartierCoordinates_action N root basis e pr (P j.val.2) (q j.val.2)
      (pair j) (hq j.val.2) (base j.val.2) (fun a v => Subtype.ext (pure a _ v.property))
      perfect weil (add j) (restrict j) z (torsionTranslate N g z) g u diff (equiv g j z)

end Q484.JointCrystal
