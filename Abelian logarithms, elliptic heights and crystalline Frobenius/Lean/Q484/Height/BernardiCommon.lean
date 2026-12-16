import Q484.Signed.CommonMultiple

namespace Q484.Height

/- §6.4. Multiply the common local index by the order of the torsion
subgroup. This also works for an empty family of local conditions. -/
theorem bernardi_common {G I : Type*} [AddCommGroup G] [AddGroup.FG G] [Finite I]
    (H : I → AddSubgroup G) (h : ∀ i, (H i).FiniteIndex) :
    ∃ m : ℕ, 0 < m ∧ (∀ i, (nsmulAddMonoidHom (α := G) m).range ≤ H i) ∧
      Module.IsTorsionFree ℤ (nsmulAddMonoidHom (α := G) m).range := by
  classical
  letI := Fintype.ofFinite I
  letI : ∀ i, (H i).FiniteIndex := h
  letI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  letI : Finite (Submodule.torsion ℤ G) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  obtain ⟨n, hn, hnH⟩ := Q484.Signed.common_local_multiple (A := fun _ : I => G) H
  let t := Nat.card (Submodule.torsion ℤ G)
  have ht : 0 < t := Nat.card_pos
  refine ⟨t*n, Nat.mul_pos ht hn, ?_, ?_⟩
  · rintro i _ ⟨x, rfl⟩
    change (t*n) • x ∈ H i
    rw [mul_smul]
    exact (H i).nsmul_mem (hnH i x) t
  · apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro r z hz
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    apply Subtype.ext
    have he : r • (z : G) = 0 := congrArg Subtype.val hz
    change (z : G) = 0
    obtain ⟨x, hx⟩ := z.property
    change (t*n) • x = (z : G) at hx
    rw [← hx, mul_smul] at he ⊢
    have hy : n • x ∈ Submodule.torsion ℤ G := by
      apply (Submodule.mem_torsion_iff (R := ℤ) _).mpr
      have ht' : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
      refine ⟨⟨r*(t : ℤ), mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hr ht')⟩, ?_⟩
      change (r*(t : ℤ)) • (n • x) = 0
      rw [mul_smul, Nat.cast_smul_eq_nsmul]
      exact he
    have hkill : t • (⟨n • x, hy⟩ : Submodule.torsion ℤ G) = 0 := card_nsmul_eq_zero'
    exact congrArg Subtype.val hkill

end Q484.Height
