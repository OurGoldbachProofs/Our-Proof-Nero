import Mathlib

namespace Q473Plus.Lie.Nearby

variable {V M I : Type} [CommRing V] [AddCommGroup M] [Module V M]
    {m d : I → ℕ}

theorem matrix_units_span [Fintype I] (Z : Submodule V M)
    (E : ∀ i, Fin (d i) → Fin (d i) → Module.End V M)
    (z : ∀ i, Fin (d i)) (B : ∀ i, Fin (m i) → M)
    (mul : ∀ i a b c, E i a b * E i b c = E i a c)
    (diag : (∑ i, ∑ a, E i a a) = 1)
    (stable : ∀ i a b x, x ∈ Z → E i a b x ∈ Z)
    (basis : ∀ i, Z.map (E i (z i) (z i)) = Submodule.span V (Set.range (B i))) :
    Z = Submodule.span V (Set.range (fun t : Σ i, Fin (m i) × Fin (d i) =>
      E t.1 t.2.2 (z t.1) (B t.1 t.2.1))) := by
  let T := Submodule.span V (Set.range (fun t : Σ i, Fin (m i) × Fin (d i) =>
    E t.1 t.2.2 (z t.1) (B t.1 t.2.1)))
  have act (i : I) (a b c : Fin (d i)) (x : M) :
      E i a b (E i b c x) = E i a c x :=
    congrArg (fun f : Module.End V M => f x) (mul i a b c)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    have decomp : (∑ i, ∑ a, E i a a x) = x := by
      simpa only [LinearMap.sum_apply,Module.End.one_apply] using
        congrArg (fun f : Module.End V M => f x) diag
    rw [← decomp]
    apply T.sum_mem
    intro i _
    apply T.sum_mem
    intro a _
    have pull : E i (z i) a x ∈ Submodule.span V (Set.range (B i)) := by
      rw [← basis]
      exact ⟨E i (z i) a x,stable i _ _ x hx,act i (z i) (z i) a x⟩
    have push : Submodule.span V (Set.range (B i)) ≤ T.comap (E i a (z i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.subset_span (show E i a (z i) (B i k) ∈
        Set.range (fun t : Σ i, Fin (m i) × Fin (d i) =>
          E t.1 t.2.2 (z t.1) (B t.1 t.2.1)) from ⟨⟨i,k,a⟩,rfl⟩)
    rw [← act i a (z i) a x]
    exact push pull
  · rintro _ ⟨⟨i,k,a⟩,rfl⟩
    have hb : B i k ∈ Z.map (E i (z i) (z i)) := by
      rw [basis]
      exact Submodule.subset_span (Set.mem_range_self k)
    obtain ⟨x,hx,hb⟩ := hb
    exact stable i a (z i) _ (hb ▸ stable i (z i) (z i) x hx)

end Q473Plus.Lie.Nearby
