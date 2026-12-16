import Mathlib

namespace Q484.Crystal

private theorem trace_subgroup_kill {P : Type*} [AddCommGroup P] (H : AddSubgroup P)
    {p : ℕ} (hp : Nat.card H = p) (x : H) : p • (x : P) = 0 := by
  have h : Nat.card H • x = 0 := card_nsmul_eq_zero'
  rw [hp] at h
  have e := congrArg H.subtype h
  rw [map_nsmul, map_zero] at e
  exact e

theorem trace_ordinary_kernel {P Q R : Type*} [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup R] (p : ℕ) [Fact p.Prime] (π : P →+ Q) (φ : P →+ R)
    [Finite φ.ker] (ordinary : Nat.card {x : P // p • x = 0} = p)
    (hp : Nat.card π.ker = p) (hd : p ∣ Nat.card φ.ker) :
    ∀ x, π x = 0 → φ x = 0 := by
  obtain ⟨a,ha⟩ := exists_prime_addOrderOf_dvd_card' p hd
  let Z := AddSubgroup.zmultiples a
  have hz : Nat.card Z = p := (Nat.card_zmultiples a).trans ha
  let : Finite {x : P // p • x = 0} :=
    Nat.finite_of_card_ne_zero (ordinary.trans_ne (Fact.out : p.Prime).ne_zero)
  let i : Z → {x : P // p • x = 0} := fun z => ⟨z.val.val, by
    have h := congrArg φ.ker.subtype (trace_subgroup_kill Z hz z)
    rw [map_nsmul, map_zero] at h
    exact h⟩
  have inj : Function.Injective i := by
    intro x y h
    have he := congrArg (fun t : {x : P // p • x = 0} => t.val) h
    exact Subtype.ext (Subtype.ext he)
  have surj := ((Nat.bijective_iff_injective_and_card i).mpr
    ⟨inj, hz.trans ordinary.symm⟩).2
  intro x hx
  obtain ⟨z,e⟩ := surj ⟨x,trace_subgroup_kill π.ker hp ⟨x,hx⟩⟩
  have ex : z.val.val = x := congrArg Subtype.val e
  rw [← ex]
  exact z.val.property

end Q484.Crystal
