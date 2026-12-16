import Q484.Height.VectorDivision

namespace Q484.Height
variable {E A V : Type*} [AddCommGroup E] [AddCommGroup A] [AddCommGroup V]

/-- Representatives (a,Y) of a marked division class satisfy [N]Y = [a]P. -/
abbrev DivisionRep (N : ℕ) (P : E) := Σ x : ℤ, {y : E // N • y = x • P}

def divisionSetoid (N : ℕ) (P : E) : Setoid (DivisionRep N P) where
  r a b := ∃ t : ℤ, b.1 = a.1 + t*N ∧ b.2.val = a.2.val + t • P
  iseqv := by
    constructor
    · intro a
      exact ⟨0,by simp,by simp⟩
    · rintro a b ⟨t,ht,hy⟩
      exact ⟨-t,by rw [ht,neg_mul,add_neg_cancel_right],
        by rw [hy,neg_smul,add_neg_cancel_right]⟩
    · rintro a b c ⟨t,ht,hy⟩ ⟨s,hs,hz⟩
      exact ⟨t+s,by rw [hs,ht,add_mul,add_assoc],by rw [hz,hy,add_smul,add_assoc]⟩

abbrev MarkedDivision (N : ℕ) (P : E) := Quotient (divisionSetoid N P)

variable (N : ℕ) (i : V →+ E) (p : E →+ A) (hi : Function.Injective i)
  (hp : Function.Surjective p) (hex : ∀ z, p z = 0 ↔ ∃ v, i v = z)
  (hN : Function.Bijective (fun v : V => N • v)) (P : E)

def divisionRepMap (a : DivisionRep N P) : DivisionRep N (p P) :=
  ⟨a.1,p a.2.val,by rw [← map_nsmul,a.2.property,map_zsmul]⟩

theorem divisionRepMap_rel (a b : DivisionRep N P) (h : (divisionSetoid N P).r a b) :
    (divisionSetoid N (p P)).r (divisionRepMap N p P a) (divisionRepMap N p P b) := by
  obtain ⟨t,ht,hy⟩ := h
  refine ⟨t,ht,?_⟩
  change p b.2.val = p a.2.val + t • p P
  rw [hy,map_add,map_zsmul]

include hi hp hex hN in
theorem divisionRepMap_reflect (a b : DivisionRep N P)
    (h : (divisionSetoid N (p P)).r (divisionRepMap N p P a) (divisionRepMap N p P b)) :
    (divisionSetoid N P).r a b := by
  obtain ⟨t,ht,hy⟩ := h
  change b.1 = a.1 + t*N at ht
  change p b.2.val = p a.2.val + t • p P at hy
  have hs : N • (a.2.val + t • P) = b.1 • P := by
    rw [smul_add,a.2.property,ht,add_smul,mul_smul,natCast_zsmul,smul_comm N t]
  let z : {y : E // N • y = b.1 • P} := ⟨a.2.val + t • P,hs⟩
  have he : b.2 = z := by
    apply (divisionEquiv N i p hi hp hex hN P b.1).injective
    apply Subtype.ext
    change p b.2.val = p (a.2.val + t • P)
    rw [map_add,map_zsmul,hy]
  exact ⟨t,ht,congrArg Subtype.val he⟩

noncomputable def vectorMarkedEquiv (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : ∀ z, p z = 0 ↔ ∃ v, i v = z)
    (hN : Function.Bijective (fun v : V => N • v)) (P : E) :
    MarkedDivision N P ≃ MarkedDivision N (p P) := by
  let f : MarkedDivision N P → MarkedDivision N (p P) := Quotient.map (divisionRepMap N p P) (divisionRepMap_rel N p P)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound (divisionRepMap_reflect N i p hi hp hex hN P x y (Quotient.exact h))
  · intro b
    refine Quotient.inductionOn b ?_
    rintro ⟨x,y⟩
    obtain ⟨z,hz⟩ := (divisionEquiv N i p hi hp hex hN P x).surjective y
    refine ⟨Quotient.mk _ ⟨x,z⟩,?_⟩
    subst y
    rfl

variable {Γ : Type*} [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ A]

def markedTranslate (fixed : ∀ g : Γ, g • P = P) (g : Γ) :
    MarkedDivision N P → MarkedDivision N P := by
  refine Quotient.map (fun a : DivisionRep N P =>
    (⟨a.1,divisionTranslate N P a.1 fixed g a.2⟩ : DivisionRep N P)) ?_
  intro a b h
  obtain ⟨t,ht,hy⟩ := h
  refine ⟨t,ht,?_⟩
  change g • b.2.val = g • a.2.val + t • P
  rw [hy,smul_add,smul_comm g t,fixed]

theorem vectorMarkedEquiv_equivariant (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (fixed : ∀ g : Γ, g • P = P) (g : Γ) (z : MarkedDivision N P) :
    vectorMarkedEquiv N i p hi hp hex hN P (markedTranslate N P fixed g z) =
      markedTranslate N (p P) (fun a => (comm a P).symm.trans (congrArg p (fixed a)))
        g (vectorMarkedEquiv N i p hi hp hex hN P z) := by
  refine Quotient.inductionOn z ?_
  intro a
  apply Quotient.sound
  refine ⟨0,?_,?_⟩
  · change a.1 = a.1 + (0 : ℤ) * N
    simp
  · change g • p a.2.val = p (g • a.2.val) + (0 : ℤ) • p P
    rw [comm,zero_smul,add_zero]

end Q484.Height

