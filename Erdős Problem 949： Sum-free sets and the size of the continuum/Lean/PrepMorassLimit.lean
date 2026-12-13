import PrepMorassChain
namespace E949.Prep
variable {ι α : Type} [LinearOrder α] [OrderBot α]

theorem limit_top {p : ℕ → Family ι α} {t : ℕ → Node ι α}
    (g : ∀ n, Good (p n)) (h : ∀ n, TopNode (p n) (t n))
    (e : ∀ i j, i ≤ j → EndExtension (p i) (p j))
    (grow : ∀ i, (t i).1 ⊂ (t (i+1)).1)
    {u : α} (above : ∀ i, (t i).2 < u) :
    ∃ q : Family ι α, Good q ∧ TopNode q ((⋃ i, (t i).1),u) ∧
      (∀ i, EndExtension (p i) q) ∧
      ∀ x ∈ q, x.1 ⊂ (⋃ i, (t i).1) → ∃ i, x ∈ p i := by
  obtain ⟨ok,inc⟩ := chain p g (fun i j =>
    ⟨max i j,e i _ (le_max_left i j),e j _ (le_max_right i j)⟩)
  have up : ∀ x ∈ ⋃ i, p i, x.1 ⊂ (⋃ i, (t i).1) ∧ x.2 < u := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have sub := (h i).2 x hi
    refine ⟨⟨sub.trans (Set.subset_iUnion (fun j => (t j).1) i),?_⟩,
      ((g i).mono x hi _ (h i).1 sub).trans_lt (above i)⟩
    intro hs
    apply (grow i).2
    exact (Set.subset_iUnion (fun j => (t j).1) (i+1)).trans (hs.trans sub)
  obtain ⟨valid,top,ext⟩ := ok.cap ((⋃ i, (t i).1),u)
    (((g 0).pos _ (h 0).1).trans (above 0)) up
  refine ⟨_,valid,top,fun i => (inc i).trans ext,?_⟩
  rintro x (rfl|hx) lt
  · exact (lt.2 (Set.Subset.refl _)).elim
  · exact Set.mem_iUnion.mp hx

#print axioms limit_top
end E949.Prep

