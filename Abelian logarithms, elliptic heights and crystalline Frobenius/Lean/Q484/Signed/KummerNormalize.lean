import Q484.Signed.KummerCharPadic

namespace Q484.Signed
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def kummerNormalize (n : ℕ) : ZMod (p ^ n) →+ kummerPrimary p where
  toFun x := x.val • kummerFraction p n
  map_zero' := by simp
  map_add' := by
    intro x y
    rw [← add_smul, nsmul_eq_nsmul_iff_modEq, kummerFraction_order,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_add]
    simp

theorem kummerNormalize_natCast (n m : ℕ) :
    kummerNormalize p n m = m • kummerFraction p n := by
  change (m : ZMod (p ^ n)).val • kummerFraction p n = _
  rw [nsmul_eq_nsmul_iff_modEq, kummerFraction_order, ← ZMod.natCast_eq_natCast_iff]
  simp

theorem kummerNormalize_injective (n : ℕ) : Function.Injective (kummerNormalize p n) := by
  intro x y h
  change x.val • kummerFraction p n = y.val • kummerFraction p n at h
  rw [nsmul_eq_nsmul_iff_modEq, kummerFraction_order, ← ZMod.natCast_eq_natCast_iff] at h
  simpa using h

theorem kummerNormalize_succ (n m : ℕ) :
    kummerNormalize p (n+1) (↑(p*m)) = kummerNormalize p n m := by
  rw [kummerNormalize_natCast, kummerNormalize_natCast, Nat.mul_comm, mul_smul,
    kummerFraction_succ]

def kummerCircle (n : ℕ) : ZMod (p ^ n) →+ AddCircle (1 : ℚ) :=
  (kummerPrimary p).subtype.comp (kummerNormalize p n)

theorem kummerCircle_succ (n : ℕ) (a : ZMod (p ^ n)) (b : ZMod (p ^ (n+1)))
    (h : b = ↑(p * a.val)) : kummerCircle p (n+1) b = kummerCircle p n a := by
  subst b
  exact congrArg Subtype.val ((kummerNormalize_succ p n a.val).trans
    (congrArg (kummerNormalize p n) (ZMod.natCast_zmod_val a)))

def kummerEval (n : ℕ) : ℤ_[p] →+ AddCircle (1 : ℚ) :=
  (kummerCircle p n).comp (PadicInt.toZModPow n).toAddMonoidHom

theorem kummerEval_fraction (n : ℕ) (a : ℤ_[p]) :
    kummerEval p n a = padicToKummer p a (kummerFraction p n) := by
  rw [padicToKummer_fraction]
  exact congrArg Subtype.val (kummerNormalize_natCast p n (a.appr n))

theorem kummerEval_succ (n : ℕ) (a : ℤ_[p]) :
    kummerEval p (n+1) (p • a) = kummerEval p n a := by
  rw [map_nsmul, kummerEval_fraction, kummerEval_fraction, ← map_nsmul,
    kummerFraction_succ]

def kummerCirclePair {U V : Type*} [AddCommGroup U] [AddCommGroup V] (n : ℕ)
    (f : V →+ U →+ ZMod (p ^ n)) : V →+ U →+ AddCircle (1 : ℚ) where
  toFun v := (kummerCircle p n).comp (f v)
  map_zero' := by ext x; simp
  map_add' := by intro a b; ext x; simp

theorem kummerCirclePair_adj {U V W T : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup T] (n : ℕ)
    (f : V →+ U →+ ZMod (p ^ n)) (g : T →+ W →+ ZMod (p ^ (n+1)))
    (res : U →+ W) (cor : T →+ V)
    (h : ∀ t u, g t (res u) = ↑(p * (f (cor t) u).val)) (t : T) (u : U) :
    kummerCirclePair p (n+1) g t (res u) = kummerCirclePair p n f (cor t) u :=
  kummerCircle_succ p n _ _ (h t u)

end
end Q484.Signed
