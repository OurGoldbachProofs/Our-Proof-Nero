import Mathlib

namespace Q484.Crystal
variable {O P : Type*} [Ring O] [AddCommGroup P]

def tracePTorsion (p : ℕ) (P : Type*) [AddCommGroup P] : AddSubgroup P where
  carrier := {z : P | p • z = 0}
  zero_mem' := smul_zero p
  add_mem' := by
    intro x y hx hy
    change p • x = 0 at hx
    change p • y = 0 at hy
    change p • (x + y) = 0
    rw [smul_add,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change p • x = 0 at hx
    change p • (-x) = 0
    rw [smul_neg,hx,neg_zero]

def traceRestrict (p : ℕ) (ρ : O →+* AddMonoid.End P) :
    O →+* AddMonoid.End (tracePTorsion p P) where
  toFun x :=
    { toFun := fun q => ⟨ρ x q.val,by
        change p • ρ x q.val = 0
        rw [← map_nsmul,show p • q.val = 0 from q.property,map_zero]⟩
      map_zero' := Subtype.ext (map_zero (ρ x))
      map_add' := fun q r => Subtype.ext (map_add (ρ x) q.val r.val) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro q
    apply Subtype.ext
    change ρ 0 q.val = 0
    rw [map_zero]
    rfl
  map_one' := by
    apply AddMonoidHom.ext
    intro q
    apply Subtype.ext
    change ρ 1 q.val = q.val
    rw [map_one]
    rfl
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro q
    apply Subtype.ext
    change ρ (x+y) q.val = ρ x q.val + ρ y q.val
    rw [map_add]
    rfl
  map_mul' := by
    intro x y
    apply AddMonoidHom.ext
    intro q
    apply Subtype.ext
    change ρ (x*y) q.val = ρ x (ρ y q.val)
    rw [map_mul]
    rfl

theorem trace_restrict_kill (p : ℕ) (ρ : O →+* AddMonoid.End P)
    (x : O) (h : traceRestrict p ρ x = 0) (q : P) (hq : p • q = 0) :
    ρ x q = 0 :=
  congrArg Subtype.val (DFunLike.congr_fun h (⟨q,hq⟩ : tracePTorsion p P))

theorem trace_torsion_generator (p : ℕ) [Fact p.Prime]
    (ordinary : Nat.card {x : P // p • x = 0} = p) :
    ∃ t : tracePTorsion p P, ∀ z : tracePTorsion p P, ∃ a : ℤ, a • t = z := by
  have h : Nat.card (tracePTorsion p P) = p := ordinary
  haveI : Finite (tracePTorsion p P) :=
    Nat.finite_of_card_ne_zero (h.trans_ne (Fact.out : p.Prime).ne_zero)
  obtain ⟨t,ht⟩ := exists_prime_addOrderOf_dvd_card' p (dvd_of_eq h.symm)
  let i := (AddSubgroup.zmultiples t).subtype
  have hs := ((Nat.bijective_iff_injective_and_card i).mpr
    ⟨Subtype.val_injective,(Nat.card_zmultiples t).trans (ht.trans h.symm)⟩).2
  refine ⟨t,?_⟩
  intro z
  obtain ⟨y,rfl⟩ := hs z
  exact AddSubgroup.mem_zmultiples_iff.mp y.property

end Q484.Crystal
