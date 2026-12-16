import Q484.Stopping.Equation

namespace Q484.Stopping

open Finset

variable {κ : Type*} [Fintype κ]

/-- Clear the coordinate denominators simultaneously. The exact size
formula omits the denominator of the coordinate being bounded. -/
theorem clear_rational_functional_size [DecidableEq κ]
    (φ : (κ → ℚ) →ₗ[ℚ] ℚ) :
    ∃ (g : κ → ℤ) (m : ℕ), 0 < m ∧ (∀ x, integralForm ℚ g x = m • φ x) ∧
      m = (∏ i, (φ (Pi.single i 1)).den) ∧
      ∀ i, (g i).natAbs = (φ (Pi.single i 1)).num.natAbs *
        ∏ j ∈ univ.erase i, (φ (Pi.single j 1)).den := by
  let a (i : κ) := φ (Pi.single i 1)
  let d (i : κ) := (a i).den
  let m := ∏ i, d i
  let g (i : κ) : ℤ := (a i).num * (↑(∏ j ∈ univ.erase i, d j) : ℤ)
  have hg (i : κ) : (g i : ℚ) = (m : ℚ) * a i := by
    unfold g m
    rw [← mul_prod_erase univ d (mem_univ i), Nat.cast_mul, Int.cast_mul,
      Int.cast_natCast, ← Rat.den_mul_eq_num]
    unfold d
    ring
  refine ⟨g, m, prod_pos (fun i _ => (a i).den_pos), ?_, rfl, ?_⟩
  · intro x
    have hx : (∑ i, x i • (Pi.single i 1 : κ → ℚ)) = x := by
      funext j
      simp [sum_apply, Pi.single_apply]
    have hφ : φ x = ∑ i, x i * a i := by
      calc
        _ = φ (∑ i, x i • (Pi.single i 1 : κ → ℚ)) := congrArg φ hx.symm
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, a]
    rw [integralForm_apply, hφ, nsmul_eq_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hg]
    ring
  · intro i
    simp only [g, Int.natAbs_mul, Int.natAbs_natCast, d, a]

theorem clear_rational_functional (φ : (κ → ℚ) →ₗ[ℚ] ℚ) :
    ∃ (g : κ → ℤ) (m : ℕ), 0 < m ∧ ∀ x, integralForm ℚ g x = m • φ x := by
  classical
  obtain ⟨g, m, hm, he, _⟩ := clear_rational_functional_size φ
  exact ⟨g, m, hm, he⟩

end Q484.Stopping
