import Q484.Smooth.GlobalChangeBound
import Q484.Smooth.GlobalChangeInverse
import Q484.Compression.CollapsedRank

namespace Q484.Smooth
open Q484.Compression Matrix MvPolynomial

private theorem properRestrict_inv {S : Type} [Fintype S] [DecidableEq S]
    (p : Finset S) (A D : Matrix S S ℂ) (h : A * D = 1)
    (hz : ∀ i ∈ p, ∀ j ∉ p, A i j = 0) :
    A.submatrix (fun i : ↥p => i.val) (fun i : ↥p => i.val) *
      D.submatrix (fun i : ↥p => i.val) (fun i : ↥p => i.val) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  let f := fun k => A i.val k * D k j.val
  calc
    _ = ∑ k ∈ p, f k := Finset.sum_attach p f
    _ = ∑ k, f k := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp [f, hz i.val i.property k hk]
    _ = (A * D) i.val j.val := rfl
    _ = _ := by rw [h]; simp [Matrix.one_apply]

variable (U : Type) [Fintype U] [DecidableEq U]
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d : ℕ} (M : α × β → Matrix (Fin d) (Fin d) ℂ)

noncomputable def globalProper :=
  fromBlocks ((globalChange M).submatrix
    (fun i : ↥((fullSelectionIndices α (β × Fin d))ᶜ) => i.val)
    (fun i : ↥((fullSelectionIndices α (β × Fin d))ᶜ) => i.val))
    0 0 (1 : Matrix U U ℂ)

open scoped Classical in
theorem globalProper_inverse (D : α × β → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ r, D r * M r = 1) : globalProper U M * globalProper U D = 1 := by
  have hp := properRestrict_inv (fullSelectionIndices α (β × Fin d))ᶜ
    (globalChange M) (globalChange D) (globalChange_inverse M D h) (by
      intro i hi j hj
      apply globalChange_zero
      intro he
      exact hj (Finset.mem_compl.mpr (fun hj' => Finset.mem_compl.mp hi (he.mpr hj'))))
  rw [globalProper, globalProper, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, hp]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

theorem globalProper_fixed (x : ↥((fullSelectionIndices α (β × Fin d))ᶜ) ⊕ U)
    (hx : x ∈ collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) U) :
    linearFormSub (globalProper U M) x = X x := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
  unfold linearFormSub
  rw [Finset.sum_eq_single_of_mem (Sum.inr u) (Finset.mem_univ _)]
  · simp [globalProper]
  · intro j _ hj
    cases j with
    | inl p => simp [globalProper]
    | inr v =>
      have hv : u ≠ v := fun he => hj (congrArg Sum.inr he.symm)
      simp [globalProper, hv]

omit [Fintype U] in
theorem globalProper_bound {B : ℝ} (hB : 0 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (x y : ↥((fullSelectionIndices α (β × Fin d))ᶜ) ⊕ U) :
    ‖globalProper U M x y‖ ≤ ((d : ℝ) * B + 1)^Fintype.card α := by
  have ho : 1 ≤ ((d : ℝ) * B + 1)^Fintype.card α :=
    one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have hz := zero_le_one.trans ho
  cases x <;> cases y
  · exact globalChange_bound M hB hM _ _
  · simpa [globalProper] using hz
  · simpa [globalProper] using hz
  · rename_i u v
    change ‖(1 : Matrix U U ℂ) u v‖ ≤ _
    rw [Matrix.one_apply]
    split <;> simp [ho, hz]

end Q484.Smooth


