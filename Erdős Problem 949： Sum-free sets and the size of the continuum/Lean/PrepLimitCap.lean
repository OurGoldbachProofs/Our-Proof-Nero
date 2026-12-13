import PrepMorassMatrix
import PrepMorassLimit

namespace E949.Prep

/-- At a countable limit we cap the union of the node families and retain
the initial matrix. Its new side condition follows from the initial bound. -/
theorem approx_cap {ι α : Type} [LinearOrder α] [OrderBot α]
    (a : ℕ → Approx ι α)
    (e : ∀ n, EndExtension (a n).nodes (a (n+1)).nodes)
    (grow : ∀ n, (a n).top.1 ⊂ (a (n+1)).top.1)
    (u : α) (above : ∀ n, (a n).top.2 < u) :
    ∃ b : Approx ι α,
      b.nodes = insert ((⋃ i, (a i).top.1),u) (⋃ i, (a i).nodes) ∧
      b.top = ((⋃ i, (a i).top.1),u) ∧
      (∀ n, EndExtension (a n).nodes b.nodes) ∧
      b.mat.verts = (a 0).mat.verts ∧ b.mat.col = (a 0).mat.col ∧
      b.mat.side = insert b.top (a 0).mat.side := by
  have le : ∀ i j, i ≤ j → EndExtension (a i).nodes (a j).nodes := by
    intro i j hij
    induction hij with
    | refl => exact ⟨Set.Subset.refl _,fun _ hy _ _ _ => hy⟩
    | step _ ih => exact ih.trans (e _)
  let t : Node ι α := ((⋃ i, (a i).top.1),u)
  obtain ⟨q,g,top,ext,below⟩ :=
    limit_top (p := fun n => (a n).nodes) (t := fun n => (a n).top)
      (fun n => (a n).good) (fun n => (a n).greatest) le grow above
  have eq : q = insert t (⋃ i, (a i).nodes) := by
    apply Set.Subset.antisymm
    · intro x hx
      have sub : x.1 ⊆ t.1 := top.2 x hx
      by_cases rev : t.1 ⊆ x.1
      · exact Or.inl (Prod.ext (Set.Subset.antisymm sub rev)
          (le_antisymm (g.mono x hx t top.1 sub) (g.mono t top.1 x hx rev)))
      · exact Or.inr (Set.mem_iUnion.mpr (below x hx ⟨sub,rev⟩))
    · rintro x (rfl|hx)
      · exact top.1
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact (ext n).1 hn
  have low : ∀ i ∈ (a 0).mat.verts, ∀ j ∈ (a 0).mat.verts,
      i ≠ j → (a 0).mat.col i j < t.2 :=
    fun i hi j hj ne => ((a 0).low i hi j hj ne).trans (above 0)
  let m : Matrix ι α := ⟨(a 0).mat.verts,insert t (a 0).mat.side,(a 0).mat.col,
    (a 0).mat.finiteV,(a 0).mat.finiteS.insert t,(a 0).mat.symm,by
      rintro Y (rfl|hy) i hi j hj ne yi yj
      · exact low i hi j hj ne
      · exact (a 0).mat.bound Y hy i hi j hj ne yi yj⟩
  have active : m.side ⊆ q := by
    rintro Y (rfl|hy)
    · exact top.1
    · exact (ext 0).1 ((a 0).active hy)
  have small : q.Countable := by
    rw [eq]
    exact (Set.countable_iUnion (fun i => (a i).small)).insert t
  exact ⟨⟨q,t,m,g,top,(a 0).support.trans (Set.subset_iUnion (fun i => (a i).top.1) 0),
    active,low,small,Set.countable_iUnion (fun i => (a i).count)⟩,
    eq,rfl,ext,rfl,rfl,rfl⟩

#print axioms approx_cap
end E949.Prep

