import Q473Plus.Volume.ToricAtlas

namespace Q473Plus.Volume.Cartier

variable {r : ℕ} {G : Type} [Group G]
    (L : AddSubgroup (Fin r → ℤ)) [Finite ((Fin r → ℤ) ⧸ L)]
    (v : Fin r → ℕ) (T : G)

noncomputable def windingIndex : ℕ :=
  addOrderOf (QuotientAddGroup.mk' L (fun i => (v i : ℤ)))

theorem windingIndex_pos : 0 < windingIndex L v :=
  (ray_first_multiple L (fun i => (v i : ℤ))).1.1

noncomputable def primitiveRay : Ray where
  length := ↑(∑ i, v i)
  e := windingIndex L v
  order := ↑(max 1 (orderOf T))
  finiteRay := IsOfFinOrder T
  length_nonneg := by positivity
  index_pos := by exact_mod_cast (show 1 ≤ windingIndex L v from windingIndex_pos L v)
  order_pos := by positivity

noncomputable def primitiveBranch {ε : ℚ} {ι : Type}
    (label : ε * (↑(∑ i, v i) : ℚ) < 1 → ι) :
    BranchData (primitiveRay L v T) ε ι where
  rank := r
  L := L
  v := fun i => (v i : ℤ)
  s := orderOf T
  label := label
  he := rfl
  hf := by
    change IsOfFinOrder T ↔ orderOf T ≠ 0
    rw [← orderOf_pos_iff, Nat.pos_iff_ne_zero]
  ho := by
    intro h
    change (↑(max 1 (orderOf T)) : ℚ) = ↑(orderOf T)
    rw [max_eq_right (show 1 ≤ orderOf T from orderOf_pos_iff.mpr h)]

/-- A column on the ray that is primitive in the new lattice has
the quotient order as its multiplicity. -/
theorem primitiveColumn {w : Fin r → ℕ} {e : ℕ}
    (hw : ∀ i, w i = e * v i)
    (hmin : IsLeast {n : ℕ | 0 < n ∧ n • (fun i => (v i : ℤ)) ∈ L} e) :
    ∀ i, w i = windingIndex L v * v i := by
  have he : e = windingIndex L v := hmin.unique (ray_first_multiple L _)
  simpa only [he] using hw

end Q473Plus.Volume.Cartier
