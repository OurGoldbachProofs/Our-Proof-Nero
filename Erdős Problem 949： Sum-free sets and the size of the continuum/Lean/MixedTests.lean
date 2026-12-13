import InitialDanger

namespace E949.Ranked
open scoped Classical
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    {ht : ι → α} {rk : ι → ι → α} {side : ι → Option Bool}
    {S U : Set (ι → ℚ)} {q d : ι → ℚ} {k : ι} {c : ℚ}

theorem mixed_test (h : OrientedPair ht rk S U q d k c)
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → ht r ≤ rank ht rk {i,j})
    (cover : ∀ i, q i ≠ 0 → d i ≠ 0 ∨ ∃ u ∈ U, (q+u) i ≠ 0)
    (m : Mixed side q) : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u) := by
  obtain ⟨⟨i,si,qi⟩,⟨j,sj,qj⟩⟩ := m
  have stable : ∀ r, r ∉ active U → q r ≠ 0 →
      d r ≠ 0 ∧ ∀ u ∈ U, (q+u) r ≠ 0 := by
    intro r hr qr
    constructor
    · rw [h.outside r hr]
      exact mul_ne_zero h.pos.ne' qr
    · intro u hu
      have e : u r = 0 := by
        by_contra ne
        exact hr (mem_active.mpr ⟨u,hu,ne⟩)
      rwa [Pi.add_apply,e,add_zero]
  have anchor : (∃ r, side r = some false ∧ r ∉ active U ∧ q r ≠ 0) ∨
      (∃ r, side r = some true ∧ r ∉ active U ∧ q r ≠ 0) := by
    have hk : k ∉ active U := fun he => h.small.not_ge (ht_le_rank ht rk he)
    cases e : side k with
    | some b =>
      cases b
      · exact Or.inl ⟨k,e,hk,h.mark⟩
      · exact Or.inr ⟨k,e,hk,h.mark⟩
    | none =>
      by_cases hi : i ∈ active U
      · refine Or.inr ⟨j,sj,?_,qj⟩
        intro hj
        apply h.small.not_ge
        have sub : ({i,j} : Finset ι) ⊆ active U := by
          intro r hr
          rcases Finset.mem_insert.mp hr with hr|hr
          · exact hr.symm ▸ hi
          · exact (Finset.mem_singleton.mp hr).symm ▸ hj
        exact (cross i si j sj k e).trans (rank_mono ht rk sub)
      · exact Or.inl ⟨i,si,hi,qi⟩
  rcases anchor with ⟨r,sr,hr,qr⟩|⟨r,sr,hr,qr⟩
  · obtain ⟨dr,ur⟩ := stable r hr qr
    rcases cover j qj with dj|⟨u,hu,uj⟩
    · exact Or.inl ⟨⟨r,sr,dr⟩,⟨j,sj,dj⟩⟩
    · exact Or.inr ⟨u,hu,⟨r,sr,ur u hu⟩,⟨j,sj,uj⟩⟩
  · obtain ⟨dr,ur⟩ := stable r hr qr
    rcases cover i qi with di|⟨u,hu,ui⟩
    · exact Or.inl ⟨⟨i,si,di⟩,⟨r,sr,dr⟩⟩
    · exact Or.inr ⟨u,hu,⟨i,si,ui⟩,⟨r,sr,ur u hu⟩⟩

#print axioms mixed_test
end E949.Ranked

