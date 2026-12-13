import Mathlib
namespace E949.Prep
abbrev Node (ι α : Type) := Set ι × α
abbrev Family (ι α : Type) := Set (Node ι α)
variable {ι α : Type} [LinearOrder α] [OrderBot α]
variable {p q : Family ι α}

structure Good (p : Family ι α) : Prop where
  pos : ∀ x ∈ p, ⊥ < x.2
  mono : ∀ x ∈ p, ∀ y ∈ p, x.1 ⊆ y.1 → x.2 ≤ y.2
  strict : ∀ x ∈ p, ∀ y ∈ p, x.1 ⊂ y.1 → x.2 < y.2
  meet : ∀ x ∈ p, ∀ y ∈ p, y.2 < x.2 →
    ∃ z ∈ p, z.1 ⊂ x.1 ∧ x.1 ∩ y.1 ⊆ z.1

def Projection (p q : Family ι α) : Prop :=
  ∀ y ∈ q, ∃ z ∈ p, z.2 = y.2 ∧ ∀ x ∈ p, x.1 ∩ y.1 ⊆ z.1 ∧ (y.1 ⊆ x.1 → z = y)

def TopNode (p : Family ι α) (t : Node ι α) : Prop :=
  t ∈ p ∧ ∀ x ∈ p, x.1 ⊆ t.1

def EndExtension (p q : Family ι α) : Prop :=
  p ⊆ q ∧ ∀ y ∈ q, ∀ x ∈ p, y.1 ⊆ x.1 → y ∈ p


theorem Projection.root (h : Projection p q) {x y : Node ι α} (hx : x ∈ p) (hy : y ∈ q)
    (s : y.1 ⊆ x.1) : y ∈ p := by
  obtain ⟨z,hz,_,r⟩ := h y hy
  exact (r x hx).2 s ▸ hz

theorem Projection.join (h : Projection p q) : EndExtension p (p ∪ q) := by
  refine ⟨Set.subset_union_left,?_⟩
  rintro y (hy|hy) x hx s
  · exact hy
  · exact h.root hx hy s

theorem Projection.meet (h : Projection p q) (g : Good p) {x y : Node ι α}
    (hx : x ∈ p) (hy : y ∈ q) (lt : y.2 < x.2) :
    ∃ z ∈ p, z.1 ⊂ x.1 ∧ x.1 ∩ y.1 ⊆ z.1 := by
  obtain ⟨w,hw,e,r⟩ := h y hy
  obtain ⟨z,hz,zx,m⟩ := g.meet x hx w hw (e.trans_lt lt)
  exact ⟨z,hz,zx,fun i hi => m ⟨hi.1,(r x hx).1 hi⟩⟩

theorem Good.join (g : Good p) (f : Good q) (h : Projection p q) (k : Projection q p) :
    Good (p ∪ q) := by
  have l := h.join
  have r : EndExtension q (p ∪ q) := by rw [Set.union_comm]; exact k.join
  constructor
  · rintro x (hx|hx)
    · exact g.pos x hx
    · exact f.pos x hx
  · rintro x hx y (hy|hy) s
    · exact g.mono x (l.2 x hx y hy s) y hy s
    · exact f.mono x (r.2 x hx y hy s) y hy s
  · rintro x hx y (hy|hy) s
    · exact g.strict x (l.2 x hx y hy s.1) y hy s
    · exact f.strict x (r.2 x hx y hy s.1) y hy s
  · rintro x (hx|hx) y (hy|hy) lt
    · obtain ⟨z,hz,m⟩ := g.meet x hx y hy lt
      exact ⟨z,l.1 hz,m⟩
    · obtain ⟨z,hz,m⟩ := h.meet g hx hy lt
      exact ⟨z,l.1 hz,m⟩
    · obtain ⟨z,hz,m⟩ := k.meet f hx hy lt
      exact ⟨z,r.1 hz,m⟩
    · obtain ⟨z,hz,m⟩ := f.meet x hx y hy lt
      exact ⟨z,r.1 hz,m⟩

theorem Good.cap (g : Good p) (t : Node ι α) (pos : ⊥ < t.2)
    (up : ∀ x ∈ p, x.1 ⊂ t.1 ∧ x.2 < t.2) :
    Good (insert t p) ∧ TopNode (insert t p) t ∧ EndExtension p (insert t p) := by
  refine ⟨?_,⟨Set.mem_insert _ _,?_⟩,⟨Set.subset_insert _ _,?_⟩⟩
  · constructor
    · rintro x (rfl|hx)
      · exact pos
      · exact g.pos x hx
    · rintro x (rfl|hx) y (rfl|hy) s
      · exact le_rfl
      · exact ((up y hy).1.2 s).elim
      · exact (up x hx).2.le
      · exact g.mono x hx y hy s
    · rintro x (rfl|hx) y (rfl|hy) s
      · exact (s.2 (Set.Subset.refl _)).elim
      · exact ((up y hy).1.2 s.1).elim
      · exact (up x hx).2
      · exact g.strict x hx y hy s
    · rintro x (rfl|hx) y (rfl|hy) lt
      · exact (lt_irrefl _ lt).elim
      · exact ⟨y,Or.inr hy,(up y hy).1,Set.inter_subset_right⟩
      · exact (lt.asymm (up x hx).2).elim
      · obtain ⟨z,hz,m⟩ := g.meet x hx y hy lt
        exact ⟨z,Or.inr hz,m⟩
  · rintro x (rfl|hx)
    · exact Set.Subset.refl _
    · exact (up x hx).1.1
  · rintro y (rfl|hy) x hx s
    · exact ((up x hx).1.2 s).elim
    · exact hy

#print axioms Good.join
#print axioms Good.cap
end E949.Prep
