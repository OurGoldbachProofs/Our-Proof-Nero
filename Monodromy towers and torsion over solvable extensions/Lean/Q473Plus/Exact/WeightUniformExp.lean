import Q473Plus.Exact.WeightUniformMap

namespace Q473Plus.Exact.Words
open scoped commutatorElement
open NormedSpace
variable {p n r : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

def uniformMatrixExponential (p n : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A]
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* A) : Prop :=
  ∃ e : Matrix (Fin n) (Fin n) ℤ_[p] → (Matrix (Fin n) (Fin n) ℤ_[p])ˣ,
    (∀ Z, (∀ i j, (p : ℤ_[p])^2 ∣ Z i j) → ι (e Z).val = exp (ι Z)) ∧
    uniformMatrixTheorem p n e

theorem weightUniformExp
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* A)
    (external : uniformMatrixExponential p n ι) (hn : 3 ≤ n) (odd : Odd n)
    (cop : Nat.Coprime r n) (hr : 30*n ≤ r)
    (j : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ →* G) (cj : Continuous j) :
    ∃ (e : Matrix (Fin n) (Fin n) ℤ_[p] → (Matrix (Fin n) (Fin n) ℤ_[p])ˣ)
      (B : ℕ → Subgroup G),
      (∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ι (e Z).val = exp (ι Z) ∧ ι (e (-Z.transpose)).val = exp (ι (-Z.transpose))) ∧
      (∀ h, IsCompact (B h : Set G)) ∧
      (∀ h, (B h : Set G) = (j ∘ e) '' (weightSL (p : ℤ_[p]) n (r*2^h) : Set _)) ∧
      (∀ h, (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1)) ∧
      (∀ h, ⁅B h,B h⁆ ≤ B (h+1)) := by
  obtain ⟨e,formula,uniform⟩ := external
  obtain ⟨B,hB⟩ := weightUniformMap e uniform hn odd cop hr j cj
  refine ⟨e,B,?_,hB⟩
  intro h Z hZ
  have hd := weightDepthTwo (hr.trans (Nat.le_mul_of_pos_right r (by positivity))) Z hZ
  exact ⟨formula Z hd,formula _ fun i k => dvd_neg.mpr (hd k i)⟩

end Q473Plus.Exact.Words
