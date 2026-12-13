import IsoCode
import IsoValid
import IsoLinear

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder

namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (A : Presentation N X) (B : Presentation N Y)

/-- For nonempty partial graphs the internal validity predicate captures
exactly linear closure and injectivity of both coordinate projections. -/
theorem valid_iff {Q : N → N → Prop}
    (hq : ∀ x y : X × Y, Q ((A.prod B).e x) ((A.prod B).e y) ↔ ∃ r : ℚ, y = r • x)
    (H : N) (L : Set (X × Y))
    (rep : ∀ z : N, z ∈ₘ H ↔ ∃ p ∈ L, (A.prod B).e p = z) :
    (Valid (A.prod B).U ((A.prod B).e 0) (A.prod B).add Q H ∧ (A.prod B).e 0 ∈ₘ H) ↔
    (0 ∈ L ∧ (∀ x ∈ L, ∀ y ∈ L, x+y ∈ L) ∧ (∀ x ∈ L, ∀ q : ℚ, q • x ∈ L) ∧ Clean L) := by
  have mem : ∀ p : X × Y, (A.prod B).e p ∈ₘ H ↔ p ∈ L := by
    intro p
    constructor
    · intro h
      obtain ⟨q,hq',he⟩ := (rep _).mp h
      exact (A.prod B).inj he ▸ hq'
    · exact fun h => (rep _).mpr ⟨p,h,rfl⟩
  constructor
  · rintro ⟨⟨_,_,add,mul,clean⟩,zero⟩
    refine ⟨(mem _).mp zero,?_,?_,?_⟩
    · intro x hx y hy
      apply (mem _).mp
      rw [← (A.prod B).law]
      exact add _ ((mem _).mpr hx) _ ((mem _).mpr hy)
    · intro x hx q
      exact (mem _).mp (mul _ ((mem _).mpr hx) _ ((A.prod B).mem _)
        ((hq _ _).mpr ⟨q,rfl⟩))
    · intro x hx y hy h
      apply (A.prod B).inj
      apply clean _ ((mem _).mpr hx) _ ((mem _).mpr hy)
      rw [A.fst B,A.fst B,A.snd B,A.snd B]
      exact h.imp (congrArg A.e) (congrArg B.e)
  · rintro ⟨zero,add,mul,clean⟩
    have hz := (mem 0).mpr zero
    refine ⟨⟨?_,Or.inl hz,?_,?_,?_⟩,hz⟩
    · intro z hz'
      obtain ⟨p,_,rfl⟩ := (rep z).mp hz'
      exact (A.prod B).mem p
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := (rep a).mp ha
      obtain ⟨y,hy,rfl⟩ := (rep b).mp hb
      rw [(A.prod B).law]
      exact (mem _).mpr (add x hx y hy)
    · intro a ha b hb h
      obtain ⟨x,hx,rfl⟩ := (rep a).mp ha
      obtain ⟨y,rfl⟩ := ((A.prod B).rep b).mp hb
      obtain ⟨q,rfl⟩ := (hq x y).mp h
      exact (mem _).mpr (mul x hx q)
    · intro a ha b hb h
      obtain ⟨x,hx,rfl⟩ := (rep a).mp ha
      obtain ⟨y,hy,rfl⟩ := (rep b).mp hb
      rw [A.fst B,A.fst B,A.snd B,A.snd B] at h
      exact congrArg (A.prod B).e (clean x hx y hy (h.imp (fun e => A.inj e) (fun e => B.inj e)))

#print axioms valid_iff
end E949.Iso

