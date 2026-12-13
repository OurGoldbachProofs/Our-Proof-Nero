import Copy

namespace E949

theorem signed_free {V : Type} [AddCommGroup V] (S P : Set V)
    (free : Free S) (sym : ∀ x ∈ S, -x ∈ S)
    (old : ∀ x ∈ S, ∀ y ∈ S, x+y ∉ P)
    (plus : ∀ x ∈ P, ∀ y ∈ P, x+y ∉ S)
    (minus : ∀ x ∈ P, ∀ y ∈ P, x-y ∉ S)
    (triple : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x+y ≠ z ∧ x+y ≠ -z) :
    Free (S ∪ {z | ∃ w ∈ P, z = w ∨ z = -w}) := by
  let T : Set V := {z | ∃ w ∈ P, z = w ∨ z = -w}
  have neg : ∀ x ∈ T, -x ∈ T := by
    rintro z ⟨w,hw,e|e⟩ <;> subst z
    · exact ⟨w,hw,Or.inr rfl⟩
    · exact ⟨w,hw,Or.inl (neg_neg _)⟩
  have ss : ∀ x ∈ S, ∀ y ∈ S, x+y ∉ T := by
    rintro x hx y hy ⟨w,hw,h|h⟩
    · exact old x hx y hy (h.symm ▸ hw)
    · apply old _ (sym x hx) _ (sym y hy)
      rw [← neg_add,h,neg_neg]
      exact hw
  have tt : ∀ x ∈ T, ∀ y ∈ T, x+y ∉ S := by
    rintro u ⟨x,hx,e|e⟩ v ⟨y,hy,f|f⟩ <;> subst u <;> subst v
    · exact plus x hx y hy
    · simpa only [sub_eq_add_neg] using minus x hx y hy
    · rw [add_comm]
      simpa only [sub_eq_add_neg] using minus y hy x hx
    · intro h
      exact plus x hx y hy (by simpa only [neg_add,neg_neg] using sym _ h)
  have pp : ∀ x ∈ P, ∀ y ∈ P, x+y ∉ T := by
    rintro x hx y hy ⟨w,hw,h|h⟩
    · exact (triple x hx y hy w hw).1 h
    · exact (triple x hx y hy w hw).2 h
  have pm : ∀ x ∈ P, ∀ y ∈ P, x + -y ∉ T := by
    rintro x hx y hy ⟨w,hw,h|h⟩
    · apply (triple w hw y hy x hx).1
      rw [← h]
      abel
    · apply (triple x hx w hw y hy).1
      calc
        x + w = x + -(x + -y) := by rw [h,neg_neg]
        _ = y := by abel
  have tf : Free T := by
    rintro u ⟨x,hx,e|e⟩ v ⟨y,hy,f|f⟩ <;> subst u <;> subst v
    · exact pp x hx y hy
    · exact pm x hx y hy
    · rw [add_comm]
      exact pm y hy x hx
    · intro h
      exact pp x hx y hy (by simpa only [neg_add,neg_neg] using neg _ h)
  have st : ∀ x ∈ S, ∀ y ∈ T, x+y ∉ S ∪ T := by
    rintro x hx y hy (h|h)
    · apply ss _ h _ (sym x hx)
      rw [show x+y + -x = y by abel]
      exact hy
    · apply tt _ h _ (neg y hy)
      rw [show x+y + -y = x by abel]
      exact hx
  change Free (S ∪ T)
  rintro x (hx|hx) y (hy|hy)
  · exact fun h => Or.elim h (free x hx y hy) (ss x hx y hy)
  · exact st x hx y hy
  · rw [add_comm]
    exact st y hy x hx
  · exact fun h => Or.elim h (tt x hx y hy) (tf x hx y hy)

#print axioms signed_free
end E949


