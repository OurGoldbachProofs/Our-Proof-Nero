import Q484.JointCrystal.CurveBoxCocycle
import Q484.JointCrystal.CurveBoxSectionSum

namespace Q484.JointCrystal
open Q484.Height
set_option maxHeartbeats 1400000

theorem curveBoxCocycleSum {I J E A L : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [AddCommGroup A] [Field L]
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (β : killedBy N A ≃+ ZMod N × ZMod N) (p : E →+ (I → A))
    (coord : I → E → J → L) (H : I → J → killedBy N A → L)
    (hn : ∀ i j x, x ≠ 0 → H i j x ≠ 0)
    (chart : ∀ i (x : killedBy N A), x ≠ 0 → ∀ z : J → L, (∀ j, z j ≠ 0) →
      ∃! y : E, p y = Pi.single i x.val ∧ ∀ j, coord i y j = z j)
    (law : ∀ i (x y : killedBy N A), x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      ∀ u v : E, p u = Pi.single i x.val → p v = Pi.single i y.val → ∀ j,
      coord i (u + v) j = coord i u j * coord i v j * poincareCocycle (H i j) x y) :
    ∃ s : I → killedBy N A →+ E,
      (∀ i x, p (s i x) = Pi.single i x.val) ∧
      (∀ i x, x ≠ 0 → ∀ j, coord i (s i x) j = H i j x) ∧
      ∀ y, torsionProjection N p (curveBoxSectionSum N s y) = y := by
  letI : Finite (killedBy N A) := Finite.of_injective β β.injective
  have size : 7 ≤ Nat.card (killedBy N A) := by
    rw [Nat.card_congr β.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
    nlinarith
  let inc (i : I) : killedBy N A →+ (I → A) :=
    AddMonoidHom.mk' (fun x => Pi.single i x.val) (by
      intro x y
      change (Pi.single i (x.val + y.val) : I → A) = _
      rw [Pi.single_add])
  choose s hs ht using fun i => curveBoxCocycle size p (inc i) (coord i) (H i)
    (hn i) (chart i) (law i)
  exact ⟨s,hs,ht,curveBoxSectionSum_proj N s p hs⟩

end Q484.JointCrystal

