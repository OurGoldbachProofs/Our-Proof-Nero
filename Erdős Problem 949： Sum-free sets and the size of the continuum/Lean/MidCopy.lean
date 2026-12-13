import Copy
namespace E949
variable {R W : Type} [AddCommGroup R] [AddCommGroup W]

def MidClosed {V : Type} [AddCommGroup V] (D : V → V → Prop) (A : Set V) :=
  ∀ x ∈ A, ∀ y ∈ A, D x y → ∃ z ∈ A, z + z = x + y

theorem insert_mid {V : Type} [AddCommGroup V] {D : V → V → Prop}
    {A : Set V} {t : V} (old : MidClosed D A)
    (sym : ∀ x ∈ A, -x ∈ A) (flip : ∀ x y, D x y → D y x)
    (neg : ∀ x y, D x y → D (-x) (-y)) (opp : ¬ D t (-t))
    (miss : ∀ x ∈ A, D x t → ∀ z ∈ enlarge A t, z+z ≠ x+t) :
    MidClosed D (enlarge A t) ↔ ∀ x ∈ A, ¬ D x t := by
  constructor
  · intro h x hx hd
    obtain ⟨z,hz,he⟩ := h x (Or.inl hx) t (Or.inr (Or.inl rfl)) hd
    exact miss x hx hd z hz he
  intro avoid
  have avoid' : ∀ x ∈ A, ¬ D x (-t) := by
    intro x hx hd
    exact avoid _ (sym x hx) (by simpa using neg _ _ hd)
  rintro x (hx|rfl|rfl) y (hy|rfl|rfl) hd
  · obtain ⟨z,hz,he⟩ := old x hx y hy hd
    exact ⟨z,Or.inl hz,he⟩
  · exact (avoid x hx hd).elim
  · exact (avoid' x hx hd).elim
  · exact (avoid y hy (flip _ _ hd)).elim
  · exact ⟨_,Or.inr (Or.inl rfl),rfl⟩
  · exact (opp hd).elim
  · exact (avoid' y hy (flip _ _ hd)).elim
  · exact (opp (flip _ _ hd)).elim
  · exact ⟨-t,Or.inr (Or.inr rfl),rfl⟩

theorem H_mid {S : Set (R × W)} (p : R) (v : W)
    (hv : v ≠ 0) (h2 : v+v ≠ 0) (h3 : v+v ≠ -v)
    (D : R × W × W → R × W × W → Prop) (low : R → Prop)
    (old : MidClosed D (Old S)) (sym : ∀ x ∈ S, -x ∈ S)
    (flip : ∀ x y, D x y → D y x) (neg : ∀ x y, D x y → D (-x) (-y))
    (opp : ¬ D (p+p,v,v) (-(p+p,v,v)))
    (left : ∀ a b, D (a,b,0) (p+p,v,v) ↔ b = v ∧ low a)
    (right : ∀ a b, D (a,0,b) (p+p,v,v) ↔ b = v ∧ low a) :
    MidClosed D (enlarge (Old S) (p+p,v,v)) ↔ ¬ ∃ r, (p+r,v) ∈ S ∧ low (p+r) := by
  have proj : ∀ x ∈ Old S, D x (p+p,v,v) →
      (x.1,v) ∈ S ∧ low x.1 ∧ ((x.2.1 = v ∧ x.2.2 = 0) ∨ (x.2.1 = 0 ∧ x.2.2 = v)) := by
    rintro ⟨a,b,c⟩ (⟨hc,hx⟩|⟨hb,hx⟩) hd
    · change c = 0 at hc
      subst c
      obtain ⟨rfl,hl⟩ := (left a b).mp hd
      exact ⟨hx,hl,Or.inl ⟨rfl,rfl⟩⟩
    · change b = 0 at hb
      subst b
      obtain ⟨rfl,hl⟩ := (right a c).mp hd
      exact ⟨hx,hl,Or.inr ⟨rfl,rfl⟩⟩
  have sy : ∀ x ∈ Old S, -x ∈ Old S := by
    rintro ⟨a,b,c⟩ (⟨hc,hx⟩|⟨hb,hx⟩)
    · exact Or.inl ⟨show -c = 0 by simp [show c = 0 from hc],sym (a,b) hx⟩
    · exact Or.inr ⟨show -b = 0 by simp [show b = 0 from hb],sym (a,c) hx⟩
  rw [insert_mid old sy flip neg opp]
  · constructor
    · rintro avoid ⟨r,hr,hl⟩
      exact avoid (p+r,v,0) (Or.inl ⟨rfl,hr⟩) ((left _ _).mpr ⟨rfl,hl⟩)
    · intro no x hx hd
      have h := proj x hx hd
      exact no ⟨x.1-p,by rw [show p+(x.1-p) = x.1 by abel]; exact ⟨h.1,h.2.1⟩⟩
  · intro x hx hd z hz he
    have e : z.2.1 + z.2.1 = x.2.1 + v := congrArg (fun a : R × W × W => a.2.1) he
    have f : z.2.2 + z.2.2 = x.2.2 + v := congrArg (fun a : R × W × W => a.2.2) he
    have ne : ∀ w : W, w = v ∨ w = 0 → w+v ≠ 0 := by
      rintro w (rfl|rfl)
      · exact h2
      · simpa using hv
    have dbl : v+v ≠ v := fun h => hv (add_right_cancel (h.trans (zero_add v).symm))
    have nd : -v + -v ≠ v := fun h => h3 (by rw [← neg_add] at h; simpa using congrArg Neg.neg h)
    rcases hz with (⟨hc,_⟩|⟨hc,_⟩)|rfl|rfl
    · rw [hc, zero_add] at f
      exact ne _ ((proj x hx hd).2.2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)) f.symm
    · rw [hc, zero_add] at e
      exact ne _ ((proj x hx hd).2.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) e.symm
    · rcases (proj x hx hd).2.2 with h|h
      · rw [h.2,zero_add] at f; exact dbl f
      · rw [h.1,zero_add] at e; exact dbl e
    · rcases (proj x hx hd).2.2 with h|h
      · rw [h.2,zero_add] at f; exact nd f
      · rw [h.1,zero_add] at e; exact nd e

#print axioms H_mid
end E949
