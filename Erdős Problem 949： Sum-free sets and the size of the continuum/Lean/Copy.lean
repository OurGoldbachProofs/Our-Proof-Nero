import Mathlib
namespace E949
variable {R W : Type} [AddCommGroup R] [AddCommGroup W]

def Old (S : Set (R × W)) : Set (R × W × W) :=
  {x | (x.2.2 = 0 ∧ (x.1,x.2.1) ∈ S) ∨ (x.2.1 = 0 ∧ (x.1,x.2.2) ∈ S)}

def Free {V : Type} [AddCommGroup V] (S : Set V) :=
  ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S

theorem old_free {S : Set (R × W)} (h : Free S) : Free (Old S) := by
  let f : R × W × W → R × W := fun x => (x.1,x.2.1+x.2.2)
  have hf : ∀ x ∈ Old S, f x ∈ S := by
    rintro x (⟨hx,hs⟩|⟨hx,hs⟩) <;> simpa [f,hx] using hs
  intro x hx y hy hz
  apply h _ (hf x hx) _ (hf y hy)
  rw [show f x + f y = f (x+y) by
    ext <;> simp [f] <;> abel]
  exact hf _ hz

theorem obstructionP (S : Set (R × W)) (p : R) (v : W) (hv : v ≠ 0) :
    (∃ x ∈ Old S, ∃ y ∈ Old S, x + y = (p+p,v,v)) ↔
    ∃ r : R, (p+r,v) ∈ S ∧ (p-r,v) ∈ S := by
  constructor
  · rintro ⟨⟨a,b,c⟩,hx,⟨d,e,f⟩,hy,h⟩
    change (a+d,b+e,c+f) = (p+p,v,v) at h
    obtain ⟨ha,hbc⟩ := Prod.mk.inj h
    obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
    change (c = 0 ∧ (a,b) ∈ S) ∨ (b = 0 ∧ (a,c) ∈ S) at hx
    change (f = 0 ∧ (d,e) ∈ S) ∨ (e = 0 ∧ (d,f) ∈ S) at hy
    refine ⟨a-p, ?_⟩
    rw [show p+(a-p) = a by abel, show p-(a-p) = d by
      apply sub_eq_zero.mp
      calc
        _ = p+p-(a+d) := by abel
        _ = 0 := by rw [ha,sub_self]]
    rcases hx with ⟨rfl,hx⟩|⟨rfl,hx⟩ <;> rcases hy with ⟨rfl,hy⟩|⟨rfl,hy⟩ <;>
      simp only [zero_add,add_zero] at hb hc <;> grind
  · rintro ⟨r,hr,hs⟩
    exact ⟨(p+r,v,0),Or.inl ⟨rfl,hr⟩,(p-r,0,v),Or.inr ⟨rfl,hs⟩,
      Prod.ext (show p+r+(p-r) = p+p by abel) (Prod.ext (add_zero v) (zero_add v))⟩

#print axioms old_free
#print axioms obstructionP
variable {V : Type} [AddCommGroup V]

def enlarge (A : Set V) (t : V) : Set V := {x | x ∈ A ∨ x = t ∨ x = -t}

theorem insert_pair {A : Set V} {t : V} (free : Free A)
    (sym : ∀ x ∈ A, -x ∈ A) (nz : t ≠ 0) (three : t+t ≠ -t)
    (twice : t+t ∉ A) :
    Free (enlarge A t) ↔ ¬ ∃ x ∈ A, ∃ y ∈ A, x+y=t := by
  constructor
  · rintro hf ⟨x,hx,y,hy,h⟩
    exact hf x (Or.inl hx) y (Or.inl hy) (Or.inr (Or.inl h))
  intro no
  have zero : (0 : V) ∉ A := fun h => free 0 h 0 h (by simpa using h)
  have old : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ enlarge A t := by
    rintro x hx y hy (h|h|h)
    · exact free x hx y hy h
    · exact no ⟨x,hx,y,hy,h⟩
    · exact no ⟨-x,sym x hx,-y,sym y hy,by rw [← neg_add,h,neg_neg]⟩
  have neg : ∀ x ∈ enlarge A t, -x ∈ enlarge A t := by
    rintro x (h|rfl|rfl)
    · exact Or.inl (sym x h)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (neg_neg _))
  have plus : ∀ x ∈ A, x+t ∉ enlarge A t := by
    rintro x hx (h|h|h)
    · exact no ⟨-x,sym x hx,x+t,h,by abel⟩
    · exact zero ((show x = 0 from add_right_cancel (h.trans (zero_add t).symm)) ▸ hx)
    · apply twice
      rw [show t+t = -x by
        have he : x = -t-t := eq_sub_of_add_eq h
        rw [he]; abel]
      exact sym x hx
  have minus : ∀ x ∈ A, x + -t ∉ enlarge A t := by
    intro x hx h
    apply plus _ (sym x hx)
    simpa only [neg_add,neg_neg] using neg _ h
  have zz : (0 : V) ∉ enlarge A t := by
    rintro (h|h|h)
    · exact zero h
    · exact nz h.symm
    · exact nz (neg_eq_zero.mp h.symm)
  have tt : t+t ∉ enlarge A t := by
    rintro (h|h|h)
    · exact twice h
    · exact nz (add_right_cancel (h.trans (zero_add t).symm))
    · exact three h
  rintro x (hx|rfl|rfl) y (hy|rfl|rfl)
  · exact old x hx y hy
  · exact plus x hx
  · exact minus x hx
  · rw [add_comm]; exact plus y hy
  · exact tt
  · rwa [add_neg_cancel]
  · rw [add_comm]; exact minus y hy
  · rwa [neg_add_cancel]
  · intro h
    exact tt (by simpa only [neg_add,neg_neg] using neg _ h)

#print axioms insert_pair
theorem copy_free {S : Set (R × W)} (h : Free S)
    (sym : ∀ x ∈ S, -x ∈ S) (p : R) (v : W)
    (hv : v ≠ 0) (h2 : v+v ≠ 0) (h3 : v+v ≠ -v) :
    Free (enlarge (Old S) (p+p,v,v)) ↔
      ¬ ∃ r : R, (p+r,v) ∈ S ∧ (p-r,v) ∈ S := by
  rw [← obstructionP S p v hv]
  apply insert_pair (old_free h)
  · rintro ⟨a,b,c⟩ (⟨hc,hx⟩|⟨hb,hx⟩)
    · exact Or.inl ⟨show -c = 0 by simp [show c = 0 from hc],sym (a,b) hx⟩
    · exact Or.inr ⟨show -b = 0 by simp [show b = 0 from hb],sym (a,c) hx⟩
  · exact fun he => hv (congrArg (fun x : R × W × W => x.2.1) he)
  · exact fun he => h3 (congrArg (fun x : R × W × W => x.2.1) he)
  · rintro (⟨h0,_⟩|⟨h0,_⟩) <;> exact h2 h0

#print axioms copy_free
end E949
