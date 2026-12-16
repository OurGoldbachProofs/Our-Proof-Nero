import Q484.Curve.StollVeryAmple

namespace Q484.Curve

theorem stoll_linear_degree_le {k X Y I : Type} [Field k]
    (v : Y → I → k) (u : X → Y) (inf : (Set.range u).Infinite)
    (degree : ℕ)
    (divisor : ∀ l : (I → k) →ₗ[k] k, (∃ x, l (v (u x)) ≠ 0) →
      ∃ D : X →₀ ℕ, (∀ x, D x ≠ 0 ↔ l (v (u x)) = 0) ∧
        ∑ x ∈ D.support, D x = degree) :
    stollLinearDegree v (Set.range u) ≤ degree := by
  classical
  apply csSup_le'
  rintro n ⟨U,fin,rfl⟩
  obtain ⟨x,hx⟩ : ∃ x, v (u x) ∉ U := by
    by_contra! h
    apply inf
    apply fin.subset
    rintro y ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,h x⟩
  have hn : U.mkQ (v (u x)) ≠ 0 := by
    intro h
    apply hx
    rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at h
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero k hn
  obtain ⟨D,hD,hd⟩ := divisor (l.comp U.mkQ) ⟨x,hl⟩
  have sub : Set.range u ∩ v ⁻¹' (U : Set (I → k)) ⊆ ↑(D.support.image u) := by
    rintro y ⟨⟨z,rfl⟩,hz⟩
    refine Finset.mem_image.mpr ⟨z,Finsupp.mem_support_iff.mpr ((hD z).mpr ?_),rfl⟩
    have h : U.mkQ (v (u z)) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hz
    rw [LinearMap.comp_apply,h,map_zero]
  calc
    _ ≤ (↑(D.support.image u) : Set Y).ncard := Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = (D.support.image u).card := by generalize D.support.image u = s; simp
    _ ≤ D.support.card := Finset.card_image_le
    _ = ∑ _x ∈ D.support, (1 : ℕ) := by simp
    _ ≤ ∑ z ∈ D.support, D z := Finset.sum_le_sum fun z hz =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
    _ = degree := hd

theorem stoll_image_infinite {X Y : Type} [TopologicalSpace Y] [T1Space Y]
    (u : X → Y) (irr : IsIrreducible (Set.range u))
    (moving : ∀ y, ∃ x, y ≠ u x) : (Set.range u).Infinite := by
  intro fin
  obtain ⟨y,hy⟩ := irr.nonempty
  obtain ⟨x,hx⟩ := moving y
  have cover : Set.range u ⊆ {y} ∪ (Set.range u \ {y}) := by
    intro z hz
    by_cases h : z = y
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp irr.isConnected.isPreconnected
    {y} (Set.range u \ {y}) isClosed_singleton (fin.sdiff.isClosed) cover
    ⟨y,hy,rfl⟩ ⟨u x,⟨x,rfl⟩,⟨x,rfl⟩,Ne.symm hx⟩
  exact hz'.2 hz

end Q484.Curve



