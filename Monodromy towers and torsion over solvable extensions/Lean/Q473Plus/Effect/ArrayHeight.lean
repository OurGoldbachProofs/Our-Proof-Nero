import Q473Plus.Effect.MonicBounds
namespace Q473Plus.Effect
open Height AdmissibleAbsValues
variable {K : Type} [Field K] [AdmissibleAbsValues K]
    {I N : Type} [Fintype I] [Nonempty I]
def arrayBound (p : I → MvPolynomial N K) (d : I → (N →₀ ℕ) → ℕ)
    (c : I → (N →₀ ℕ) → ℕ → ℤ) : ℕ :=
  1 + ∑ i, ∑ s ∈ (p i).support, (1 + ∑ j ∈ Finset.range (d i s + 1), (c i s j).natAbs)

theorem array_height (p : I → MvPolynomial N K) (d : I → (N →₀ ℕ) → ℕ)
    (c : I → (N →₀ ℕ) → ℕ → ℤ)
    (eq : ∀ i, ∀ s ∈ (p i).support, (p i).coeff s ^ (d i s+1) =
      ∑ j ∈ Finset.range (d i s+1), (c i s j : K) * (p i).coeff s ^ j) :
    max (mulHeightBound p) 1 ≤ (arrayBound p d c : ℝ) ^ totalWeight K := by
  apply integral_height p _ (by unfold arrayBound; omega)
  · intro v _ i
    let b := fun i => ∑ s ∈ (p i).support, (1 + ∑ j ∈ Finset.range (d i s + 1), (c i s j).natAbs)
    have h : b i ≤ arrayBound p d c := (Finset.single_le_sum (f := b)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ 1)
    refine le_trans ?_ (Nat.cast_le.mpr h)
    unfold b
    rw [Finsupp.sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro s hs
    push_cast
    exact monic_arch v _ _ _ (eq i s hs)
  · intro v i s hs
    exact monic_fin v.val (isNonarchimedean _ v.property) _ _ _ (eq i s hs)

theorem log_cost {u : ℝ} (hu : 0 < u) (b r : ℕ) (hb : u ≤ (b : ℝ)^r) :
    Real.log u ≤ (r : ℝ)*b := by
  have hp := hu.trans_le hb
  have h := Real.log_le_log hu hb
  rw [Real.log_pow] at h
  rcases Nat.eq_zero_or_pos b with e|e
  · simp [e] at h ⊢
    exact h
  exact h.trans (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos
    (by exact_mod_cast e : (0:ℝ) < b)).trans (sub_le_self _ zero_le_one)) (by positivity))
end Q473Plus.Effect
