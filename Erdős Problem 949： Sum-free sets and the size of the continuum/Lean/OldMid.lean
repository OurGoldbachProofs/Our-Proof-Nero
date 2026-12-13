import MidCopy

namespace E949
variable {R W : Type} [AddCommGroup R] [AddCommGroup W]

theorem old_mid {S : Set (R × W)} {D : R × W × W → R × W × W → Prop}
    (flip : ∀ x y, D x y → D y x)
    (cross : ∀ a b c d, b ≠ 0 → d ≠ 0 → ¬ D (a,b,0) (c,0,d))
    (left : MidClosed (fun x y : R × W => D (x.1,x.2,0) (y.1,y.2,0)) S)
    (right : MidClosed (fun x y : R × W => D (x.1,0,x.2) (y.1,0,y.2)) S) :
    MidClosed D (Old S) := by
  have ll : ∀ a b c d, (a,b) ∈ S → (c,d) ∈ S → D (a,b,0) (c,d,0) →
      ∃ z ∈ Old S, z + z = (a,b,0) + (c,d,0) := by
    intro a b c d hx hy h
    obtain ⟨z,hz,he⟩ := left (a,b) hx (c,d) hy h
    exact ⟨(z.1,z.2,0),Or.inl ⟨rfl,hz⟩, Prod.ext (congrArg (fun t : R × W => t.1) he)
      (Prod.ext (congrArg (fun t : R × W => t.2) he) rfl)⟩
  have rr : ∀ a b c d, (a,b) ∈ S → (c,d) ∈ S → D (a,0,b) (c,0,d) →
      ∃ z ∈ Old S, z + z = (a,0,b) + (c,0,d) := by
    intro a b c d hx hy h
    obtain ⟨z,hz,he⟩ := right (a,b) hx (c,d) hy h
    exact ⟨(z.1,0,z.2),Or.inr ⟨rfl,hz⟩, Prod.ext (congrArg (fun t : R × W => t.1) he)
      (Prod.ext rfl (congrArg (fun t : R × W => t.2) he))⟩
  have lr : ∀ a b c d, (a,b) ∈ S → (c,d) ∈ S → D (a,b,0) (c,0,d) →
      ∃ z ∈ Old S, z + z = (a,b,0) + (c,0,d) := by
    intro a b c d hx hy h
    by_cases hb : b = 0
    · subst b
      exact rr a 0 c d hx hy h
    by_cases hd : d = 0
    · subst d
      exact ll a b c 0 hx hy h
    exact (cross a b c d hb hd h).elim
  rintro ⟨a,b,c⟩ hx ⟨d,e,f⟩ hy h
  change (c = 0 ∧ (a,b) ∈ S) ∨ (b = 0 ∧ (a,c) ∈ S) at hx
  change (f = 0 ∧ (d,e) ∈ S) ∨ (e = 0 ∧ (d,f) ∈ S) at hy
  rcases hx with ⟨rfl,hx⟩|⟨rfl,hx⟩ <;> rcases hy with ⟨rfl,hy⟩|⟨rfl,hy⟩
  · exact ll a b d e hx hy h
  · exact lr a b d f hx hy h
  · obtain ⟨z,hz,he⟩ := lr d e a c hy hx (flip _ _ h)
    exact ⟨z,hz,he.trans (add_comm _ _)⟩
  · exact rr a c d f hx hy h

#print axioms old_mid
end E949

