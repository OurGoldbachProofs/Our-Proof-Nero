import Q484.Height.MarkedDivision

namespace Q484.Height

variable {E Γ : Type*} [AddCommGroup E] (l m : ℕ) (P : E)

def reduceDivisionRep (a : DivisionRep (l*m) P) : DivisionRep l P :=
  ⟨a.1,m • a.2.val,by rw [← mul_smul,a.2.property]⟩

def reduceMarked : MarkedDivision (l*m) P → MarkedDivision l P := by
  refine Quotient.map (reduceDivisionRep l m P) ?_
  intro a b h
  obtain ⟨t,ht,hy⟩ := h
  refine ⟨t*m,?_,?_⟩
  · change b.1 = a.1 + t * (m : ℤ) * l
    rw [ht,Nat.cast_mul]
    ring
  · change m • b.2.val = m • a.2.val + (t * (m : ℤ)) • P
    rw [hy,smul_add,mul_smul,natCast_zsmul,smul_comm m t]

theorem reduceMarked_surjective (divides : Function.Surjective (fun x : E => m • x)) :
    Function.Surjective (reduceMarked l m P) := by
  intro b
  refine Quotient.inductionOn b ?_
  rintro ⟨x,y⟩
  obtain ⟨z,hz⟩ := divides y.val
  change m • z = y.val at hz
  have hs : (l*m) • z = x • P := by rw [mul_smul,hz,y.property]
  refine ⟨Quotient.mk _ ⟨x,⟨z,hs⟩⟩,?_⟩
  apply Quotient.sound
  refine ⟨0,?_,?_⟩
  · change x = x + (0 : ℤ) * l
    simp
  · change y.val = m • z + (0 : ℤ) • P
    rw [hz,zero_smul,add_zero]

variable [Group Γ] [DistribMulAction Γ E]

theorem reduceMarked_action (fixed : ∀ g : Γ, g • P = P)
    (g : Γ) (z : MarkedDivision (l*m) P) :
    reduceMarked l m P (markedTranslate (l*m) P fixed g z) =
      markedTranslate l P fixed g (reduceMarked l m P z) := by
  refine Quotient.inductionOn z ?_
  intro a
  apply Quotient.sound
  refine ⟨0,?_,?_⟩
  · change a.1 = a.1 + (0 : ℤ) * l
    simp
  · change g • m • a.2.val = m • g • a.2.val + (0 : ℤ) • P
    rw [smul_comm g m,zero_smul,add_zero]

end Q484.Height
