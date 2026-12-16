import Q484.Perimeter.Tree

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical

variable {S T : Type}

theorem TreeSpan.transport {p : S → ℝ × ℝ} {V : Set S} {L : ℝ}
    (h : TreeSpan p V L) (e : S ≃ T) :
    TreeSpan (fun j => p (e.symm j)) (e '' V) L := by
  induction h with
  | root i =>
    rw [Set.image_singleton]
    exact TreeSpan.root _
  | @step V L a b _ ha hb ih =>
    rw [Set.image_insert_eq]
    have hne : e b ∉ e '' V := by
      rintro ⟨i, hi, he⟩
      exact hb (e.injective he ▸ hi)
    have hs := TreeSpan.step ih (Set.mem_image_of_mem e ha) hne
    simpa only [Equiv.symm_apply_apply] using hs

/-- Reindex the sites before using the pair prices on finite ordinals. -/
theorem uniform_tree_sites {ok : ProbeImage → Prop} [Fintype S] [Nontrivial S]
    (net : ProbeNetworkLaw ok) (f : ProbeImage) (hf : ok f)
    (p : S → ℝ × ℝ) {L : ℝ} (h : TreeSpan p Set.univ L) :
    f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L := by
  let e := Fintype.equivFin S
  letI : Nontrivial (Fin (Fintype.card S)) := e.injective.nontrivial
  let x := fun j => p (e.symm j)
  have hs : TreeSpan x Set.univ L := by
    have ht := h.transport e
    rw [Set.image_univ, e.surjective.range_eq] at ht
    exact ht
  obtain ⟨Q,t,hn⟩ := net.normal f hf _ x
  have he := probeSelectorEquiv e x hn
  rw [show (fun i => x (e i)) = p from funext fun i => congrArg p (e.symm_apply_apply i)] at he
  exact he.symm.le.trans (uniform_tree net f hf x hs)

end Q484.Perimeter
