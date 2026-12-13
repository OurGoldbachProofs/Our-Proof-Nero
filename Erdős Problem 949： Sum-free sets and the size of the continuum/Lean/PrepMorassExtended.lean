import PrepMorassMatrix
namespace E949.Prep.Approx
variable {ι α : Type} [LinearOrder α] [OrderBot α] {p q : Approx ι α} {f g : ι → ι}
theorem Twin.extended (h : Twin p q f) (k : Twin q p g)
    (ab : ¬ p.top.1 ⊆ q.top.1) (ba : ¬ q.top.1 ⊆ p.top.1)
    (u : α) (pu : p.top.2 < u) (qu : q.top.2 < u) :
    ∃ r : Approx ι α, r.Extends p ∧ r.Extends q ∧ r.nodes = insert (p.top.1 ∪ q.top.1,u) (p.nodes ∪ q.nodes) ∧ r.top = (p.top.1 ∪ q.top.1,u) := by
  have hz := q.good.pos _ q.greatest.1
  have t := h.reflect k
  have up : ∀ x ∈ p.nodes ∪ q.nodes, x.1 ⊂ p.top.1 ∪ q.top.1 ∧ x.2 < u := by
    rintro x (hx|hx)
    · have sub := p.greatest.2 x hx
      exact ⟨⟨sub.trans Set.subset_union_left,
        fun e => ba (Set.subset_union_right.trans (e.trans sub))⟩,
        (p.good.mono x hx _ p.greatest.1 sub).trans_lt pu⟩
    · have sub := q.greatest.2 x hx
      exact ⟨⟨sub.trans Set.subset_union_right,
        fun e => ab (Set.subset_union_left.trans (e.trans sub))⟩,
        (q.good.mono x hx _ q.greatest.1 sub).trans_lt qu⟩
  obtain ⟨ok,top,ext⟩ := (p.good.join q.good k.proj h.proj).cap
    (p.top.1 ∪ q.top.1,u) (hz.trans qu) up
  have right : EndExtension q.nodes (p.nodes ∪ q.nodes) := by
    rw [Set.union_comm]; exact h.proj.join
  let m : Matrix ι α := ⟨_,_,Matrix.merged p.mat q.mat ⊥,
    p.mat.finiteV.union q.mat.finiteV,p.mat.finiteS.union q.mat.finiteS,
    Matrix.merged_symm _ _ _,t.valid hz⟩
  have lo : ∀ i ∈ m.verts, ∀ j ∈ m.verts, i ≠ j → m.col i j < u := by
    intro i _ j _ ne
    change Matrix.merged p.mat q.mat ⊥ i j < u
    unfold Matrix.merged
    split
    · next a => exact (p.low i a.1 j a.2 ne).trans pu
    · split
      · next a => exact (q.low i a.1 j a.2 ne).trans qu
      · exact hz.trans qu
  refine ⟨⟨_,_,m,ok,top,Set.union_subset_union p.support q.support,
    (Set.union_subset_union p.active q.active).trans (Set.subset_insert _ _),
    lo,(p.small.union q.small).insert _,p.count.union q.count⟩,
    ⟨k.proj.join.trans ext,Set.subset_union_left,Set.subset_union_left,?_⟩,
    ⟨right.trans ext,Set.subset_union_right,Set.subset_union_right,?_⟩,rfl,rfl⟩
  · intro i hi j hj _
    exact ite_eq_left ⟨hi,hj⟩
  · intro i hi j hj ne
    exact t.right ⊥ hi hj ne

#print axioms Twin.extended
end E949.Prep.Approx
