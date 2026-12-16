import Q484.Compression.CornerLinear

noncomputable section
namespace Q484.Compression
open MvPolynomial Finset

variable {ι : Type*} [DecidableEq ι] (S : Finset (Finset ι)) (ρ : ι → ℂ)

def cornerDownMatrix : Matrix ↥S ↥S ℂ :=
  Matrix.of fun q c => cornerWeight ρ q.val c.val

theorem cornerDown_mul_neg
    (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) :
    cornerDownMatrix S ρ * cornerDownMatrix S (-ρ) = 1 := by
  ext q c
  rw [Matrix.mul_apply]
  let f := fun t => cornerWeight ρ q.val t * cornerWeight (-ρ) t c.val
  calc
    _ = ∑ t ∈ S, f t := by
      refine sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · exact fun t _ => t.property
      · exact fun _ _ _ _ h => Subtype.ext h
      · exact fun t ht => ⟨⟨t, ht⟩, mem_univ _, rfl⟩
      · exact fun _ _ => rfl
    _ = ∑ t ∈ c.val.powerset, f t := by
      symm
      have hsub : c.val.powerset ⊆ S := fun t ht =>
        hS c.val c.property t (mem_powerset.mp ht)
      refine sum_subset hsub ?_
      intro t _ ht
      have hn : ¬ t ⊆ c.val := mt mem_powerset.mpr ht
      simp [f, cornerWeight, hn]
    _ = cornerWeight (ρ + -ρ) q.val c.val :=
      corner_convolution c.val ρ (-ρ) q.val c.val (Subset.refl _)
    _ = _ := by
      rw [add_neg_cancel, Matrix.one_apply]
      by_cases h : q = c
      · subst c
        simp [cornerWeight]
      rw [if_neg h]
      by_cases hqc : q.val ⊆ c.val
      · have hn : (c.val \ q.val).Nonempty := by
          by_contra he
          exact h (Subtype.ext (Subset.antisymm hqc
            (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he))))
        obtain ⟨i, hi⟩ := hn
        rw [cornerWeight, if_pos hqc, Finset.prod_eq_zero hi (by simp)]
      · simp [cornerWeight, hqc]

theorem cornerDown_neg_mul
    (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) :
    cornerDownMatrix S (-ρ) * cornerDownMatrix S ρ = 1 := by
  simpa only [neg_neg] using cornerDown_mul_neg S (-ρ) hS

theorem cornerDown_fixed (q : ↥S) (hq : ∀ c : ↥S, q.val ⊆ c.val → c = q) :
    linearFormSub (cornerDownMatrix S ρ) q = X q := by
  unfold linearFormSub
  rw [sum_eq_single_of_mem q (mem_univ _)]
  · simp [cornerDownMatrix, cornerWeight]
  · intro c _ hc
    have hn : ¬ q.val ⊆ c.val := mt (hq c) hc
    simp only [cornerDownMatrix, Matrix.of_apply, cornerWeight, if_neg hn, map_zero, zero_mul]

end Q484.Compression
