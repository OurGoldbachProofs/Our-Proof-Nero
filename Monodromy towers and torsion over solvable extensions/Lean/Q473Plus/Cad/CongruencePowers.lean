import Q473Plus.Cad.MatrixRational

namespace Q473Plus.Cad

variable {G : Type*} [Group G] {K : ℕ → Type*} [∀ j, Group (K j)]

theorem congruence_powers (p : ℕ) (π : ∀ j, G →* K j)
    (hm : Antitone fun j => (π j).ker)
    (step : ∀ i, 0 < i → ∀ x ∈ (π i).ker, x ^ p ∈ (π (i+1)).ker)
    (i : ℕ) (hi : 0 < i) (j : ℕ) :
    IsPGroup p ((π j).comp (π i).ker.subtype).range := by
  intro y
  obtain ⟨x,hx⟩ := y.property
  have h (n : ℕ) : (x : G) ^ p ^ n ∈ (π (i+n)).ker := by
    induction n with
    | zero => simpa using x.property
    | succ n ih =>
      rw [pow_succ, pow_mul]
      exact step (i+n) (by omega) _ ih
  refine ⟨j, Subtype.ext ?_⟩
  change y.val ^ p ^ j = 1
  rw [← hx]
  change π j x ^ p ^ j = 1
  rw [← map_pow]
  exact hm (show j ≤ i+j by omega) (h j)

end Q473Plus.Cad
