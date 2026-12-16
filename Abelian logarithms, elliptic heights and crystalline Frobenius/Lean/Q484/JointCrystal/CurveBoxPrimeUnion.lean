import Q484.Height.VectorTorsion

namespace Q484.JointCrystal
open Q484.Height

def curveBoxPrimeUnion (p : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ∃ N : ℕ, 0 < N ∧ N.Coprime p ∧ N • x = 0}
  zero_mem' := ⟨1,by decide,by simp,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨N,hn,hp,hx⟩ ⟨M,hm,hq,hy⟩
    refine ⟨N*M,mul_pos hn hm,hp.mul_left hq,?_⟩
    rw [smul_add,mul_smul N M y,hy,smul_zero,mul_comm N M,mul_smul,hx,smul_zero,zero_add]
  neg_mem' := by
    rintro x ⟨N,hn,hp,hx⟩
    exact ⟨N,hn,hp,by rw [smul_neg,hx,neg_zero]⟩

variable {A : Type*} [AddCommGroup A]

def curveBoxPrimeTransition {N M : ℕ} (h : N ∣ M) :
    killedBy N A →+ killedBy M A where
  toFun x := ⟨x.val,by
    change M • x.val = 0
    obtain ⟨k,hk⟩ := h
    rw [hk,mul_comm,mul_smul,show N • x.val = 0 from x.property,smul_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem curveBoxPrimeTransition_injective {N M : ℕ} (h : N ∣ M) :
    Function.Injective (curveBoxPrimeTransition (A := A) h) :=
  fun _ _ e => by
    have he := congrArg Subtype.val e
    exact Subtype.ext he

def curveBoxPrimeInclusion (p N : ℕ) (hn : 0 < N) (hp : N.Coprime p) :
    killedBy N A →+ curveBoxPrimeUnion p A where
  toFun x := ⟨x.val,N,hn,hp,x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem curveBoxPrimeInclusion_injective (p N : ℕ) (hn : 0 < N) (hp : N.Coprime p) :
    Function.Injective (curveBoxPrimeInclusion (A := A) p N hn hp) :=
  fun _ _ e => by
    have he := congrArg Subtype.val e
    exact Subtype.ext he

theorem curveBoxPrimeInclusion_transition (p N M : ℕ) (hn : 0 < N) (hp : N.Coprime p)
    (hm : 0 < M) (hq : M.Coprime p) (h : N ∣ M) (x : killedBy N A) :
    curveBoxPrimeInclusion p M hm hq (curveBoxPrimeTransition h x) =
      curveBoxPrimeInclusion p N hn hp x := rfl

variable (p : ℕ) [Fact p.Prime]
    (basis : ∀ N : ℕ, 0 < N → N.Coprime p → killedBy N A ≃+ ZMod N × ZMod N)

private theorem curveBoxPrimeLevel : 7 ≤ p * 7 + 1 ∧ (p * 7 + 1).Coprime p := by
  have hp := (Fact.out : p.Prime)
  refine ⟨by have := hp.pos; omega, Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_)⟩
  intro h
  exact hp.not_dvd_one (by simpa using Nat.dvd_sub h (dvd_mul_right p 7))

include basis in
theorem curveBoxPrimePair :
    ∃ a b : curveBoxPrimeUnion p A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b := by
  let N := p * 7 + 1
  have hn : 7 ≤ N := (curveBoxPrimeLevel p).1
  have hp : N.Coprime p := (curveBoxPrimeLevel p).2
  have pos : 0 < N := by omega
  letI : Fact (1 < N) := ⟨by omega⟩
  let f := (curveBoxPrimeInclusion p N pos hp).comp (basis N pos hp).symm.toAddMonoidHom
  have inj : Function.Injective f := (curveBoxPrimeInclusion_injective p N pos hp).comp
    (basis N pos hp).symm.injective
  refine ⟨f (1,0),f (0,1),?_,?_,?_,?_⟩
  · intro e
    exact one_ne_zero (α := ZMod N) (congrArg Prod.fst (inj (e.trans (map_zero f).symm)))
  · intro e
    exact one_ne_zero (α := ZMod N) (congrArg Prod.snd (inj (e.trans (map_zero f).symm)))
  · intro e
    exact one_ne_zero (α := ZMod N) (congrArg Prod.fst (inj e))
  · intro e
    rw [← map_neg] at e
    have h := congrArg Prod.fst (inj e)
    simp at h

include basis in
noncomputable def curveBoxPrimeSeven : Fin 7 ↪ curveBoxPrimeUnion p A := by
  let N := p * 7 + 1
  have hn : 7 ≤ N := (curveBoxPrimeLevel p).1
  have hp : N.Coprime p := (curveBoxPrimeLevel p).2
  have pos : 0 < N := by omega
  letI : NeZero N := ⟨pos.ne'⟩
  refine ⟨fun k => curveBoxPrimeInclusion p N pos hp
    ((basis N pos hp).symm ((k.val : ZMod N),0)),?_⟩
  intro k l h
  have eq := (basis N pos hp).symm.injective (curveBoxPrimeInclusion_injective p N pos hp h)
  have hv : (k.val : ZMod N) = (l.val : ZMod N) := congrArg Prod.fst eq
  apply Fin.ext
  have he := congrArg ZMod.val hv
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (k.isLt.trans_le hn),
    Nat.mod_eq_of_lt (l.isLt.trans_le hn)] at he

end Q484.JointCrystal

