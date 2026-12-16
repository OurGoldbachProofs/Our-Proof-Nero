import Q473Plus.Effect.ArrayHeight
namespace Q473Plus.Effect
open Height
variable {K : Type} [Field K] [AdmissibleAbsValues K]
    {I J N : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Finite N] {a : ℕ}

theorem array_exceptional {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    (rational : X → Prop) (aux : Set X) (ca : IsClosed aux) (na : auxᶜ.Nonempty)
    (H : X → I → K) (T : X → J → K) (P : X → N → K)
    (ha : 0 < a) (p : I × J → MvPolynomial N K) (deg : ∀ i, (p i).IsHomogeneous a)
    (presentation : ∀ x ∉ aux, rational x → H x ≠ 0 ∧ T x ≠ 0 ∧
      ∃ s : K, s ≠ 0 ∧ ∀ i j, (p (i,j)).eval (P x) = s * (H x i * T x j ^ a))
    (d : I × J → (N →₀ ℕ) → ℕ) (c : I × J → (N →₀ ℕ) → ℕ → ℤ)
    (eq : ∀ i, ∀ s ∈ (p i).support, (p i).coeff s ^ (d i s+1) =
      ∑ j ∈ Finset.range (d i s+1), (c i s j : K) * (p i).coeff s ^ j)
    (D r : ℕ) (hd : 0 < D) (hr : 0 < r) (weight : totalWeight K = r)
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x ∉ E, rational x → logHeight (P x) - logHeight (T x) ≤
      (logHeight (P x) - logHeight (T x))/2 + Real.log D / r +
        negativeThreshold ((r : ℚ) * arrayBound p d c / (2*a)) (D / (r : ℚ))) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rational x} ⊆ aux ∪ E := by
  refine canonical_exceptional rational aux ca na H T P ha p deg presentation
    _ _ _ ?_ ?_ E ce ne vojta
  · have b := array_height p d c eq
    rw [weight] at b
    push_cast
    exact div_le_div_of_nonneg_right (log_cost (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      _ _ b) (by positivity)
  · push_cast
    exact div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos
      (by exact_mod_cast hd : (0:ℝ) < D)).trans (sub_le_self _ zero_le_one)) (by positivity)
end Q473Plus.Effect
