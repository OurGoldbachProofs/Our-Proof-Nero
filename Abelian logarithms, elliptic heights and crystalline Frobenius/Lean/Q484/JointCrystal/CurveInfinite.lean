import Q484.JointCrystal.CurvePureTower

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine

theorem CurveBetti.infinite {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] {W : WeierstrassCurve.Affine K}
    (d : CurveBetti W L) : Infinite (Point (W.baseChange L)) := by
  constructor
  intro h
  letI := h
  let n := Nat.card (Point (W.baseChange L))
  have hb : Nat.card (killedBy (n+1) (Point (W.baseChange L))) ≤ n :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [d.ha _ (Nat.succ_ne_zero n)] at hb
  nlinarith

end Q484.JointCrystal
