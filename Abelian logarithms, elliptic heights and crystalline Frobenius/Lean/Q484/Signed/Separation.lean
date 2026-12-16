import Mathlib

namespace Q484.Signed

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Q484, lines 3924–3934. Pull back the coordinate pairing along
a retraction which annihilates the prescribed vector. -/
theorem cm_separating_form (U : Submodule K V) [FiniteDimensional K U]
    {v : V} (hv : v ∉ U) :
    ∃ B : V →ₗ[K] V →ₗ[K] K, (∀ x y, B x y = B y x) ∧
      (∀ y, B v y = 0) ∧ (∀ x : U, (∀ y : U, B x y = 0) → x = 0) := by
  classical
  obtain ⟨p, hp, hvp⟩ := LinearMap.exists_extend_of_notMem
    (LinearMap.id : U →ₗ[K] U) hv 0
  have hfix (x : U) : p x = x := LinearMap.congr_fun hp x
  let b := Module.finBasis K U
  let c := fun i => (b.coord i).comp p
  let B : V →ₗ[K] V →ₗ[K] K := ∑ i, (c i).smulRight (c i)
  have hB (x y : V) : B x y = ∑ i, b.repr (p x) i * b.repr (p y) i := by
    simp only [B, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x y
    rw [hB, hB]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro y
    simp [hB, hvp]
  · intro x hx
    apply b.repr.injective
    ext i
    have hi := hx (b i)
    rw [hB, hfix, hfix, b.repr_self] at hi
    simpa [Finsupp.single_apply] using hi

theorem cm_separating_subspaces (W U : Submodule K V) [FiniteDimensional K U]
    (h : ¬ W ≤ U) :
    ∃ B : V →ₗ[K] V →ₗ[K] K, (∀ x y, B x y = B y x) ∧
      (∃ x : W, x ≠ 0 ∧ ∀ y : W, B x y = 0) ∧
      (∀ x : U, (∀ y : U, B x y = 0) → x = 0) := by
  obtain ⟨v, hw, hu⟩ := Set.not_subset.mp (show ¬ (W : Set V) ⊆ U from h)
  obtain ⟨B, hs, hz, hn⟩ := cm_separating_form U hu
  refine ⟨B, hs, ⟨⟨v, hw⟩, ?_, fun y => hz y⟩, hn⟩
  intro he
  have hv : v = 0 := congrArg Subtype.val he
  exact hu (hv.symm ▸ U.zero_mem)

end Q484.Signed
