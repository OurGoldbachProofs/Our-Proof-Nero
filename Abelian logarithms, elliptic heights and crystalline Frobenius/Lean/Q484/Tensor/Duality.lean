import Q484.Tensor.Separation

namespace Q484.Tensor

open scoped Classical

/-- Faithfulness of the complex phase used in the conditioning matrix. -/
theorem sep_phase (N : ℤ) (hn : N ≠ 0) (x y : ℤ) :
    Complex.exp ((x : ℂ) / N * (2 * Real.pi * Complex.I)) =
    Complex.exp ((y : ℂ) / N * (2 * Real.pi * Complex.I)) ↔ N ∣ x - y := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast hn
  have ht : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub,
    ← sub_mul, ← sub_div, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h := (div_eq_iff hN).mp (mul_right_cancel₀ ht hk)
    rw [mul_comm] at h
    exact ⟨k, by exact_mod_cast h⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← Int.cast_sub, hk, Int.cast_mul, mul_comm (N : ℂ), mul_div_cancel_right₀ _ hN]

/-- Character orthogonality in the conditioned matrix. Division by the
second character is the inverse Fourier weight. -/
theorem sep_orthogonal {G : Type*} [AddCommGroup G] [Fintype G]
    (χ ψ : G → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ψ x ≠ 0) (hd : χ ≠ ψ) :
    ∑ x, χ x / ψ x = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hd
  have e : (χ a / ψ a) * (∑ x, χ x / ψ x) = ∑ x, χ x / ψ x := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft a) (fun x => χ x / ψ x))
    apply Finset.sum_congr rfl
    intro x _
    change _ = χ (a+x) / ψ (a+x)
    rw [hχ, hψ, div_mul_div_comm]
  have hz : (χ a / ψ a - 1) * (∑ x, χ x / ψ x) = 0 := by
    rw [sub_mul, one_mul, e, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (fun h => ha ((div_eq_one_iff_eq (hn a)).mp h)))

/-- Equal restrictions may occur repeatedly. The Fourier row gives the
entire block, with arbitrary weights including f(h)^i/i!. -/
theorem sep_extract {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    (χ : ι → G → ℂ) (hm : ∀ i x y, χ i (x+y) = χ i x * χ i y)
    (hn : ∀ i x, χ i x ≠ 0) (w : ι → ℂ) (j : ι) :
    (∑ x, (∑ i, w i * χ i x) / χ j x) =
      (Fintype.card G : ℂ) * ∑ i ∈ Finset.univ.filter
        (fun i => χ i = χ j), w i := by
  classical
  simp only [Finset.sum_div, mul_div_assoc]
  rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  by_cases e : χ i = χ j
  · simp [e, div_self, hn, mul_comm]
  · rw [if_neg e, sep_orthogonal _ _ (hm i) (hm j) (hn j) e, mul_zero, mul_zero]

/-- The phase has period N and is faithful modulo N. Here u,v index vv,vS.
Testing on the full integral preimage avoids choosing residue representatives. -/
theorem sep_frequency_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι) (m r H : ℤ) (hm : 0 < m)
    (phase : ℤ → ℂ) (hp : ∀ x y, phase x = phase y ↔ m*r ∣ x-y)
    (f g : ι → ℤ) (hc : ∀ i, |f i - g i| < m*r)
    (he : ∀ t : ι → ℤ, m ∣ t u - H*t v →
      phase (∑ i, f i * t i) = phase (∑ i, g i * t i)) :
    (∀ i, i ≠ u → i ≠ v → f i = g i) ∧ ∀ i, r ∣ f i - g i := by
  have test (i : ι) (k : ℤ)
      (hk : m ∣ (if u = i then k else 0) - H*(if v = i then k else 0)) :
      m*r ∣ (f i - g i)*k := by
    have h := (hp _ _).mp (he (fun j => if j = i then k else 0) hk)
    simpa [mul_ite, sub_mul] using h
  constructor
  · intro i hu hv
    have h := test i 1 (by simp [Ne.symm hu, Ne.symm hv])
    rw [mul_one] at h
    by_contra hne
    exact (not_le.mpr (hc i)) (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne))
      (by rcases le_total 0 (f i - g i) with e | e
          · rwa [abs_of_nonneg e]
          · rw [abs_of_nonpos e]; exact dvd_neg.mpr h))
  · intro i
    have h := test i m (dvd_sub (by split <;> simp)
      (dvd_mul_of_dvd_right (by split <;> simp) _))
    obtain ⟨k, hk⟩ := h
    refine ⟨k, mul_left_cancel₀ hm.ne' ?_⟩
    rw [← mul_assoc, ← hk, mul_comm]

/-- The two surviving coordinates on Z(b) are b² and -b. -/
theorem sep_block_distance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι) (huv : u ≠ v) (m r H : ℤ) (hm : 0 < m) (hr : 0 ≤ r)
    (phase : ℤ → ℂ) (hp : ∀ x y, phase x = phase y ↔ m*r ∣ x-y)
    (f g : ι → ℤ) (hne : f ≠ g) (hc : ∀ i, |f i - g i| < m*r)
    (he : ∀ t : ι → ℤ, m ∣ t u - H*t v →
      phase (∑ i, f i * t i) = phase (∑ i, g i * t i))
    (b : ℂ) (z : ι → ℂ) (hz : z u = b^2) (hv : z v = -b) :
    (r : ℝ) * ‖b‖ * min 1 |b.im| ≤
      ‖(∑ i, (f i : ℂ)*z i) - ∑ i, (g i : ℂ)*z i‖ := by
  obtain ⟨supp, hd⟩ := sep_frequency_support u v m r H hm phase hp f g hc he
  obtain ⟨P, hP⟩ := hd u
  obtain ⟨Q, hQ⟩ := hd v
  have nz : P ≠ 0 ∨ -Q ≠ 0 := by
    by_contra! e
    apply hne
    funext i
    by_cases hi : i = u
    · subst i
      apply sub_eq_zero.mp
      rw [hP, e.1, mul_zero]
    by_cases hj : i = v
    · subst i
      apply sub_eq_zero.mp
      have eq : Q = 0 := by simpa using e.2
      rw [hQ, eq, mul_zero]
    exact supp i hi hj
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul, ← Int.cast_sub]
  have cut : (∑ i, ((f i - g i : ℤ) : ℂ)*z i) =
      ∑ i ∈ ({u, v} : Finset ι), ((f i - g i : ℤ) : ℂ)*z i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [supp i hi.1 hi.2]
  rw [cut, Finset.sum_pair huv, hP, hQ, hz, hv]
  convert separation_lower_bound (r : ℝ) (by exact_mod_cast hr) b P (-Q) nz using 1
  <;> push_cast <;> congr 1 <;> ring

end Q484.Tensor
