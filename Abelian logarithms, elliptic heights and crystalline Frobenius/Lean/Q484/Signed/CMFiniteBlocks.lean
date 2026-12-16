import Mathlib

namespace Q484.Signed
open MvPolynomial

/-- A polynomial relation in the full marked family only involves the
blocks meeting its finite set of variables. -/
theorem cm_finite_blocks {I F L : Type*} {ι : I → Type*}
    [Field F] [Field L] [Algebra F L]
    (x : (Σ i, ι i ⊕ Sym2 (ι i)) → L)
    (h : ∀ b : Finset I, AlgebraicIndependent F
      (fun z : Σ i : ↥b, ι i.val ⊕ Sym2 (ι i.val) => x ⟨z.1.val, z.2⟩)) :
    AlgebraicIndependent F x := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  let b := p.vars.image Sigma.fst
  let e : (Σ i : ↥b, ι i.val ⊕ Sym2 (ι i.val)) → (Σ i, ι i ⊕ Sym2 (ι i)) :=
    fun z => ⟨z.1.val, z.2⟩
  have he : Function.Injective e := by
    rintro ⟨⟨i, hi⟩, u⟩ ⟨⟨j, hj⟩, v⟩ huv
    change (⟨i, u⟩ : Σ k, ι k ⊕ Sym2 (ι k)) = ⟨j, v⟩ at huv
    cases huv
    rfl
  obtain ⟨q, eq⟩ := exists_rename_eq_of_vars_subset_range p e he (by
    intro z hz
    exact ⟨⟨⟨z.1, Finset.mem_image_of_mem Sigma.fst hz⟩, z.2⟩, rfl⟩)
  rw [← eq, aeval_rename] at hp
  have hq : q = 0 := (h b).eq_zero_of_aeval_eq_zero q hp
  rw [← eq, hq, map_zero]

end Q484.Signed
