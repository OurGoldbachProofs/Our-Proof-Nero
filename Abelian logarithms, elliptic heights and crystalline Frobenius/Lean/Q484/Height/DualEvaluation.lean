import Q484.Height.WeilTransfer

namespace Q484.Height

variable {L T A Γ : Type} [Field L] [AddCommGroup T] [AddCommGroup A]
  (N : ℕ) [Fact N.Prime]
  (root : killedBy N (Additive Lˣ) ≃+ ZMod N)
  (basis : killedBy N A ≃+ (ZMod N × ZMod N))
  (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
  (pr : T →+ killedBy N A)
  (value : T →+ (A → killedBy N (Additive Lˣ))) (q : A)

/-- Evaluation at the chosen division point and restriction to the
pure dual give all values by additivity in the dual argument. -/
noncomputable def dualEvaluation :
    T →+ ((ZMod N × (ZMod N × ZMod N)) →+ ZMod N) where
  toFun y := {
    toFun := fun z => z.1 * root (value y q) + root (e (pr y) (basis.symm z.2))
    map_zero' := by simp
    map_add' := by
      intro z w
      simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]
      abel }
  map_zero' := by
    apply AddMonoidHom.ext
    intro z
    simp
  map_add' y y' := by
    apply AddMonoidHom.ext
    intro z
    change z.1 * root (value (y + y') q) + root (e (pr (y + y')) (basis.symm z.2)) =
      (z.1 * root (value y q) + root (e (pr y) (basis.symm z.2))) +
      (z.1 * root (value y' q) + root (e (pr y') (basis.symm z.2)))
    simp only [map_add,Pi.add_apply,AddMonoidHom.add_apply,mul_add]
    abel

theorem dualEvaluation_pure (y : T) (w : ZMod N × ZMod N) :
    dualEvaluation N root basis e pr value q y (0,w) =
      weilTransfer N root basis e (basis (pr y)) w := by
  change 0 * root (value y q) + root (e (pr y) (basis.symm w)) = _
  rw [zero_mul,zero_add,weilTransfer_apply,basis.symm_apply_apply]

theorem dualEvaluation_mark (y : T) :
    dualEvaluation N root basis e pr value q y (1,0) = root (value y q) := by
  change 1 * root (value y q) + root (e (pr y) (basis.symm 0)) = _
  simp

theorem dualEvaluation_shift (z z' : T) (a : A) (u : ZMod N × ZMod N)
    (diff : a - q = (basis.symm u).val)
    (translate : ∀ t : killedBy N A, value z' (q + t.val) = value z' q + e (pr z') t)
    (invariant : value z' a = value z q) :
    dualEvaluation N root basis e pr value q z' (1,u) =
      dualEvaluation N root basis e pr value q z (1,0) := by
  have h := translate (basis.symm u)
  have ha : q + (a - q) = a := by abel
  rw [← diff,ha,invariant] at h
  rw [dualEvaluation_mark]
  change 1 * root (value z' q) + root (e (pr z') (basis.symm u)) = _
  rw [one_mul,← map_add,← h]

end Q484.Height


