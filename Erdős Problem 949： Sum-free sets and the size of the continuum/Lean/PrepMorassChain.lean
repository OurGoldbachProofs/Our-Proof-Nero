import PrepMorass
namespace E949.Prep
variable {ι α : Type} [LinearOrder α] [OrderBot α]
variable {p q r : Family ι α}

theorem projection_of_map (f : ι → ι)
    (map : ∀ y ∈ q, (f '' y.1,y.2) ∈ p)
    (fix : ∀ x ∈ p, ∀ y ∈ q, ∀ i ∈ x.1 ∩ y.1, f i = i) : Projection p q := by
  intro y hy
  refine ⟨_,map y hy,rfl,?_⟩
  intro x hx
  constructor
  · intro i hi
    exact ⟨i,hi.2,fix x hx y hy i hi⟩
  · intro s
    refine Prod.ext ?_ rfl
    change f '' y.1 = y.1
    apply Set.Subset.antisymm
    · rintro _ ⟨i,hi,rfl⟩
      rwa [fix x hx y hy i ⟨s hi,hi⟩]
    · intro i hi
      exact ⟨i,hi,fix x hx y hy i ⟨s hi,hi⟩⟩

theorem chain {I : Type} (F : I → Family ι α)
    (ok : ∀ i, Good (F i))
    (dir : ∀ i j, ∃ k, EndExtension (F i) (F k) ∧ EndExtension (F j) (F k)) :
    Good (⋃ i, F i) ∧ ∀ i, EndExtension (F i) (⋃ i, F i) := by
  have both : ∀ x ∈ ⋃ i, F i, ∀ y ∈ ⋃ i, F i, ∃ k, x ∈ F k ∧ y ∈ F k := by
    intro x hx y hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k,a,b⟩ := dir i j
    exact ⟨k,a.1 hi,b.1 hj⟩
  constructor
  · constructor
    · intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact (ok i).pos x hi
    · intro x hx y hy
      obtain ⟨k,a,b⟩ := both x hx y hy
      exact (ok k).mono x a y b
    · intro x hx y hy
      obtain ⟨k,a,b⟩ := both x hx y hy
      exact (ok k).strict x a y b
    · intro x hx y hy lt
      obtain ⟨k,a,b⟩ := both x hx y hy
      obtain ⟨z,hz,m⟩ := (ok k).meet x a y b lt
      exact ⟨z,Set.mem_iUnion.mpr ⟨k,hz⟩,m⟩
  · intro i
    refine ⟨Set.subset_iUnion F i,?_⟩
    intro y hy x hx s
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k,a,b⟩ := dir i j
    exact a.2 y (b.1 hj) x hx s

#print axioms chain
#print axioms projection_of_map
theorem EndExtension.trans (h : EndExtension p q) (k : EndExtension q r) : EndExtension p r :=
  ⟨h.1.trans k.1,fun y hy x hx s => h.2 y (k.2 y hy x (h.1 hx) s) x hx s⟩

theorem amalgam (g : Good p) (f : Good q) (h : Projection p q) (k : Projection q p)
    {a b : Node ι α} (ha : TopNode p a) (hb : TopNode q b)
    (ab : ¬ a.1 ⊆ b.1) (ba : ¬ b.1 ⊆ a.1) (u : α) (au : a.2 < u) (bu : b.2 < u) :
    ∃ t : Family ι α, Good t ∧ TopNode t (a.1 ∪ b.1,u) ∧ EndExtension p t ∧ EndExtension q t := by
  have up : ∀ x ∈ p ∪ q, x.1 ⊂ a.1 ∪ b.1 ∧ x.2 < u := by
    rintro x (hx|hx)
    · exact ⟨⟨(ha.2 x hx).trans Set.subset_union_left,
        fun e => ba (Set.subset_union_right.trans (e.trans (ha.2 x hx)))⟩,
        (g.mono x hx a ha.1 (ha.2 x hx)).trans_lt au⟩
    · exact ⟨⟨(hb.2 x hx).trans Set.subset_union_right,
        fun e => ab (Set.subset_union_left.trans (e.trans (hb.2 x hx)))⟩,
        (f.mono x hx b hb.1 (hb.2 x hx)).trans_lt bu⟩
  obtain ⟨ok,top,ext⟩ := (g.join f h k).cap (a.1 ∪ b.1,u) ((g.pos a ha.1).trans au) up
  have right : EndExtension q (p ∪ q) := by rw [Set.union_comm]; exact k.join
  exact ⟨_,ok,top,h.join.trans ext,right.trans ext⟩

#print axioms amalgam
end E949.Prep
