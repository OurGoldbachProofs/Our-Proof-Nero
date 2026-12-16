import Q484.JointCrystal.CurveBoxJetDual

namespace Q484.JointCrystal
noncomputable section
variable (K : Type*) [Field K]

theorem curveBoxJetFst_ne_zero (u : Additive (DualNumber K)ˣ) :
    u.toMul.val.fst ≠ 0 := (curveBoxJetRed K u).toMul.ne_zero

def curveBoxJetNegLog : Additive (DualNumber K)ˣ →+ K where
  toFun u := -u.toMul.val.snd / u.toMul.val.fst
  map_zero' := by
    change -(0 : K)/1 = 0
    simp
  map_add' u v := by
    have hu := curveBoxJetFst_ne_zero K u
    have hv := curveBoxJetFst_ne_zero K v
    change -(u.toMul.val.fst*v.toMul.val.snd + u.toMul.val.snd*v.toMul.val.fst) /
      (u.toMul.val.fst*v.toMul.val.fst) = -u.toMul.val.snd / u.toMul.val.fst +
      -v.toMul.val.snd / v.toMul.val.fst
    field_simp
    ring

theorem curveBoxJetNegLog_incl (t : K) :
    curveBoxJetNegLog K (curveBoxJetIncl K t) = t := by
  change -(-t)/1 = t
  rw [neg_neg,div_one]

theorem curveBoxJetNegLog_read (u : Additive (curveBoxJetSubgroup K)) :
    curveBoxJetNegLog K (Additive.ofMul u.toMul.val) = curveBoxJetRead K u := by
  change -u.toMul.val.val.snd / u.toMul.val.val.fst = -u.toMul.val.val.snd
  rw [show u.toMul.val.val.fst = 1 from u.toMul.property,div_one]

end
end Q484.JointCrystal
