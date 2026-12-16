import Mathlib

namespace Q484.Crystal

theorem trace_slope_outside {G : Type*} [AddCommGroup G] {N : ℕ}
    (card : Nat.card {P : G // N • P = 0} = N^2)
    (T : G) (hT : N • T = 0) (nonzero : T ≠ 0) (positive : 0 < N) :
    ∃ R : G, N • R = 0 ∧ R ∉ AddSubgroup.zmultiples T := by
  have large : 1 < N := by
    by_contra! h
    have e : N = 1 := by omega
    rw [e,one_smul] at hT
    exact nonzero hT
  have ord := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hT
  have pos : 0 < addOrderOf T := Nat.pos_of_dvd_of_pos ord positive
  have fin : Finite (AddSubgroup.zmultiples T) := Nat.finite_of_card_ne_zero
    ((Nat.card_zmultiples T).trans_ne pos.ne')
  by_contra! h
  let u : {P : G // N • P = 0} → AddSubgroup.zmultiples T :=
    fun P => ⟨P.val,h P.val P.property⟩
  have inj : Function.Injective u := fun _ _ e => Subtype.ext (congrArg (fun z : AddSubgroup.zmultiples T => (z : G)) e)
  have hc := Nat.card_le_card_of_injective u inj
  rw [card,Nat.card_zmultiples] at hc
  have := hc.trans (Nat.le_of_dvd positive ord)
  nlinarith

end Q484.Crystal

