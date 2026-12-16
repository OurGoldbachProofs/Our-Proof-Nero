import Q484.Readout.ShiftDirection

namespace Q484.Readout
open Matrix

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n l : ℕ}

theorem shiftDirection_isUnit
    (f : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (forms : Fin l → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ) (δ : Fin l → ℂ)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (hi : i = f.symm (.inl ())) (he : ∀ j k, e j k = f.symm (.inr (j,k)))
    (hper : ∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ k, (shiftBaseFreq f w j k : ℂ) * y k)
    (hmark : ∀ w, forms w none (t mark) =
      2 * Real.pi * Complex.I * shiftBaseMark f w + δ w) :
    IsUnit (shiftDirection forms δ i e).det := by
  rw [← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  have hτ : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have decomp (v : Fin l → ℂ) : ∑ j, v j • (Pi.single j 1 : Fin l → ℂ) = v := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have atRow (v : Fin l → ℂ) (w : Fin l) :
      ((shiftDirection forms δ i e)ᵀ *ᵥ v) w =
        -v i * δ w + ∑ j, forms w j (fun k => v (e j k)) := by
    let L := characterDirection (forms w) (δ w) i (fun j => e j)
    change (∑ j, L (Pi.single j 1) * v j) = L v
    conv_rhs => rw [← decomp v, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hz (j : Option (Fin n)) (x : Fin n → ℂ) : forms i j x = 0 := by
    obtain ⟨y, rfl⟩ := (period.trans t).surjective x
    change forms i j (t (period y)) = 0
    rw [← periodMatrix_apply, hper]
    simp [shiftBaseFreq, hi]
  have hδ : δ i ≠ 0 := by
    intro h
    have hm := hmark i
    rw [hz, h, add_zero] at hm
    exact hτ (by simpa [shiftBaseMark, hi] using hm.symm)
  intro v u h
  have hvi : v i = u i := by
    have h' := congrFun h i
    simp only [atRow, hz, Finset.sum_const_zero, add_zero] at h'
    exact neg_injective (mul_right_cancel₀ hδ h')
  have coord (v : Fin l → ℂ) (j : Option (Fin n)) (k : Fin n) :
      (∑ a, forms (e j k) a (fun m => v (e a m))) =
        2 * Real.pi * Complex.I * ((period.trans t).symm (fun m => v (e j m))) k := by
    have aux (a : Option (Fin n)) :
        (fun m => v (e a m)) =
          periodMatrix period t *ᵥ (period.trans t).symm (fun m => v (e a m)) := by
      rw [periodMatrix_apply]
      exact ((period.trans t).apply_symm_apply _).symm
    rw [Finset.sum_eq_single j]
    · conv_lhs => rw [aux j, hper]
      simp [shiftBaseFreq, he]
    · intro a _ ha
      rw [aux a, hper]
      simp [shiftBaseFreq, he, Ne.symm ha]
    · simp
  have hblock (j : Option (Fin n)) :
      (fun k => v (e j k)) = (fun k => u (e j k)) := by
    apply (period.trans t).symm.injective
    funext k
    have h' := congrFun h (e j k)
    rw [atRow, atRow, hvi, coord v j k, coord u j k] at h'
    exact mul_left_cancel₀ hτ (add_left_cancel h')
  funext w
  obtain ⟨x, rfl⟩ := f.symm.surjective w
  rcases x with (_ | ⟨j,k⟩)
  · simpa only [hi] using hvi
  · rw [← he]
    exact congrFun (hblock j) k

end Q484.Readout

