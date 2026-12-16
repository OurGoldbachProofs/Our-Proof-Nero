import Mathlib

namespace Q484.Crystal
open IsLocalRing PowerSeries
variable {A : Type*} [CommRing A] [IsLocalRing A]

private theorem ps_max (f : A⟦X⟧) :
    f ∈ maximalIdeal (A⟦X⟧) ↔ constantCoeff f ∈ maximalIdeal A := by
  change ¬ IsUnit f ↔ ¬ IsUnit (constantCoeff f)
  rw [PowerSeries.isUnit_iff_constantCoeff]

theorem powerSeries_coeff_mem {f : A⟦X⟧} {n : ℕ}
    (h : f ∈ maximalIdeal (A⟦X⟧)^n) (i : ℕ) :
    coeff i f ∈ maximalIdeal A ^ (n-i) := by
  induction n generalizing f i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro p hp q hq
      rw [coeff_mul]
      apply Ideal.sum_mem
      intro k hk
      have e : k.1 + k.2 = i := by simpa using hk
      by_cases hz : k.2 = 0
      · have he : k.1 = i := by omega
        rw [hz,he,coeff_zero_eq_constantCoeff_apply]
        apply Ideal.pow_le_pow_right (show n+1-i ≤ n-i+1 by omega)
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih hp i) ((ps_max q).mp hq)
      · exact Ideal.mul_mem_right _ _
          (Ideal.pow_le_pow_right (show n+1-i ≤ n-k.1 by omega) (ih hp _))
    · intro p q hp hq
      rw [map_add]
      exact Ideal.add_mem _ hp hq

theorem powerSeries_mem_of_coeff {f : A⟦X⟧} {n : ℕ}
    (h : ∀ i, coeff i f ∈ maximalIdeal A ^ (n-i)) :
    f ∈ maximalIdeal (A⟦X⟧)^n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have c : constantCoeff f ∈ maximalIdeal A^(n+1) := by
      simpa [coeff_zero_eq_constantCoeff_apply] using h 0
    have cm : C (constantCoeff f) ∈ maximalIdeal (A⟦X⟧)^(n+1) := by
      have le : Ideal.map (C : A →+* A⟦X⟧) (maximalIdeal A) ≤ maximalIdeal (A⟦X⟧) := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        change C x ∈ maximalIdeal (A⟦X⟧)
        rw [ps_max, constantCoeff_C]
        exact hx
      apply pow_le_pow_left' le (n+1)
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ c
    rw [eq_shift_mul_X_add_const f]
    refine Ideal.add_mem _ ?_ cm
    rw [pow_succ]
    refine Ideal.mul_mem_mul (ih ?_) ((ps_max _).mpr (by simp))
    intro i
    simpa using h (i+1)

theorem powerSeries_complete (A : Type*) [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (A⟦X⟧)) (A⟦X⟧) where
  haus' f h := by
    ext i
    rw [map_zero]
    apply IsHausdorff.haus' (I := maximalIdeal A)
    intro n
    have hf : f ∈ maximalIdeal (A⟦X⟧)^(n+i) := by
      simpa [SModEq.sub_mem] using h (n+i)
    simpa [SModEq.sub_mem] using powerSeries_coeff_mem hf i
  prec' f h := by
    have lim (i : ℕ) : ∃ x : A, ∀ n : ℕ,
        coeff i (f (n+i)) - x ∈ maximalIdeal A^n := by
      obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I := maximalIdeal A)
        (fun n => coeff i (f (n+i))) (by
          intro m n hmn
          have hf : f (m+i) - f (n+i) ∈ maximalIdeal (A⟦X⟧)^(m+i) := by
            simpa [SModEq.sub_mem] using h (Nat.add_le_add_right hmn i)
          simpa [SModEq.sub_mem] using powerSeries_coeff_mem hf i)
      exact ⟨x, fun n => by simpa [SModEq.sub_mem] using hx n⟩
    choose x hx using lim
    refine ⟨PowerSeries.mk x, ?_⟩
    intro n
    suffices f n - PowerSeries.mk x ∈ maximalIdeal (A⟦X⟧)^n by
      simpa [SModEq.sub_mem] using this
    apply powerSeries_mem_of_coeff
    intro i
    rw [map_sub,coeff_mk]
    by_cases hi : i ≤ n
    · simpa [Nat.sub_add_cancel hi] using hx i (n-i)
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]

end Q484.Crystal
