import Mathlib

namespace Q484.Crystal

theorem trace_dual_two {G : Type*} [AddCommGroup G]
    (β δ : AddMonoid.End G) (t : ℤ) (sum : β + δ = (t : AddMonoid.End G))
    (odd : Odd t) [Finite δ.ker] (even : Even (Nat.card δ.ker))
    [Finite {x : G // (2 : ℕ) • x = 0}]
    (small : Nat.card {x : G // (2 : ℕ) • x = 0} ≤ 2) :
    ∀ x : G, (2 : ℕ) • x = 0 → β x = x := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a,ha⟩ := exists_prime_addOrderOf_dvd_card' 2 (even_iff_two_dvd.mp even)
  let Z := AddSubgroup.zmultiples a
  have hz : Nat.card Z = 2 := (Nat.card_zmultiples a).trans ha
  let i : Z → {x : G // (2 : ℕ) • x = 0} := fun z => ⟨z.val.val, by
    have h : Nat.card Z • z = 0 := card_nsmul_eq_zero'
    rw [hz] at h
    have e := congrArg (δ.ker.subtype.comp Z.subtype) h
    rw [map_nsmul,map_zero] at e
    exact e⟩
  have inj : Function.Injective i := by
    intro x y h
    have e := congrArg (fun t : {x : G // (2 : ℕ) • x = 0} => t.val) h
    exact Subtype.ext (Subtype.ext e)
  have surj := ((Nat.bijective_iff_injective_and_card i).mpr
    ⟨inj, le_antisymm (Nat.card_le_card_of_injective i inj) (small.trans hz.ge)⟩).2
  intro x hx
  obtain ⟨z,e⟩ := surj ⟨x,hx⟩
  have ex : z.val.val = x := congrArg Subtype.val e
  have hδ : δ x = 0 := by rw [← ex]; exact z.val.property
  have h : β x + δ x = (t : AddMonoid.End G) x :=
    congrArg (fun f : AddMonoid.End G => f x) sum
  rw [hδ,add_zero,AddMonoid.End.intCast_apply] at h
  obtain ⟨n,rfl⟩ := odd
  have hx' : (2 : ℤ) • x = 0 := by simpa only [two_zsmul,two_nsmul] using hx
  rw [h,add_smul,one_smul,mul_comm (2 : ℤ),mul_smul,hx',smul_zero,zero_add]

end Q484.Crystal

