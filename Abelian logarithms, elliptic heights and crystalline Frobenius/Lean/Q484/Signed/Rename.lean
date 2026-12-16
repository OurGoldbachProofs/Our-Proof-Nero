import Mathlib

namespace Q484.Signed
open MvPolynomial

/- Adjoining unused variables to the generic determinant preserves
irreducibility. Degrees in any variable outside the block are zero
in both factors of a hypothetical factorization. -/
theorem irreducible_rename_of_embedding {ι κ K : Type*} [Field K] [Nonempty ι]
    (e : ι ↪ κ) {p : MvPolynomial ι K} (hp : Irreducible p) :
    Irreducible (rename e p) := by
  classical
  have hin := rename_injective (R := K) e e.injective
  have hn : rename e p ≠ 0 := fun he => hp.ne_zero (hin (he.trans (map_zero _).symm))
  constructor
  · intro hu
    have ht := hu.map (rename (R := K) (Function.invFun e))
    have hr : Function.invFun e ∘ e = id := funext (Function.leftInverse_invFun e.injective)
    rw [rename_rename, hr, rename_id_apply] at ht
    exact hp.not_isUnit ht
  · intro a b hab
    have ha : a ≠ 0 := fun hz => hn (by rw [hab, hz, zero_mul])
    have hb : b ≠ 0 := fun hz => hn (by rw [hab, hz, mul_zero])
    have hf (i : κ) (h : i ∉ Set.range e) : a.degreeOf i = 0 ∧ b.degreeOf i = 0 := by
      have hzero : (rename e p).degreeOf i = 0 := by
        by_contra hne
        obtain ⟨j, _, hj⟩ := mem_vars_rename e p (mem_vars_iff_degreeOf_ne_zero.mpr hne)
        exact h ⟨j, hj⟩
      rw [hab, degreeOf_mul_eq ha hb] at hzero
      exact Nat.add_eq_zero_iff.mp hzero
    obtain ⟨a', rfl⟩ := exists_rename_eq_of_vars_subset_range a e e.injective (by
      intro i hi
      exact Classical.byContradiction fun h => (mem_vars_iff_degreeOf_ne_zero.mp hi) (hf i h).1)
    obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b e e.injective (by
      intro i hi
      exact Classical.byContradiction fun h => (mem_vars_iff_degreeOf_ne_zero.mp hi) (hf i h).2)
    rw [← map_mul] at hab
    exact (hp.isUnit_or_isUnit (hin hab)).imp (fun h => h.map (rename e))
      (fun h => h.map (rename e))

end Q484.Signed

