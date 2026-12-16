import Q473Plus.Surface.WeightedError

namespace Q473Plus.Surface
open Matrix
variable {I : Type*} [Fintype I] {p n t : ℕ} [Fact p.Prime] {w : I → ℤ}
    {X : Matrix I I ℤ_[p]}

theorem weightedError_mulVec (hn : 0 < n) (hw : ∀ i, -(n : ℤ) ≤ w i ∧ w i ≤ n)
    {k : ℕ} (ht : n*k+2*n ≤ t) (hX : X ∈ weightedError p n w t) (v : I → ℤ_[p]) :
    ∃ u : I → ℤ_[p], X *ᵥ v = (p : ℤ_[p])^k • u := by
  have h (i : I) : (p : ℤ_[p])^k ∣ (X *ᵥ v) i := by
    change (p : ℤ_[p])^k ∣ ∑ j, X i j * v j
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (weightedError_depth hn hw ht hX i j) _
  choose u hu using h
  exact ⟨u,funext hu⟩

theorem weightedError_eight (hn : 0 < n) (hw : ∀ i, -(n : ℤ) ≤ w i ∧ w i ≤ n)
    {a : ℕ} (ha : a*n ≤ t) (hX : X ∈ weightedError p n w (t+8*n)) (v : I → ℤ_[p]) :
    ∃ u : I → ℤ_[p], X *ᵥ v = (p : ℤ_[p])^(a+2) • u := by
  refine weightedError_mulVec hn hw ?_ hX v
  rw [Nat.mul_add,Nat.mul_comm n a,Nat.mul_comm n 2]
  omega

end Q473Plus.Surface

