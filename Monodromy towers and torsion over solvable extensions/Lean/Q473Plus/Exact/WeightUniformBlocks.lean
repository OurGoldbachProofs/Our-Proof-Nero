import Q473Plus.Exact.WeightUniformInside
import Q473Plus.Exact.WeightUniformExp
import Q473Plus.Exact.WeightUniformTranspose

namespace Q473Plus.Exact.Words
open NormedSpace
open scoped commutatorElement
variable {p n r : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem weightUniformBlocks
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* T) (ci : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ a, ι ((p : ℤ_[p])^2 • a) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (external : uniformMatrixExponential p n ι) (hn : 3 ≤ n) (odd : Odd n)
    (cop : Nat.Coprime r n) (hr : 30*n ≤ r)
    (j : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ →* G) (cj : Continuous j) :
    ∃ (e : Matrix (Fin n) (Fin n) ℤ_[p] → (Matrix (Fin n) (Fin n) ℤ_[p])ˣ)
      (B : ℕ → Subgroup G),
      (∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ι (e Z).val = exp (ι Z) ∧ ι ((e Z)⁻¹).val.transpose = exp (ι (-Z.transpose))) ∧
      (∀ h, IsCompact (B h : Set G)) ∧
      (∀ h, (B h : Set G) = (j ∘ e) '' (weightSL (p : ℤ_[p]) n (r*2^h) : Set _)) ∧
      (∀ h, (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1)) ∧
      (∀ h, ⁅B h,B h⁆ ≤ B (h+1)) := by
  obtain ⟨e,B,formula,hB⟩ := weightUniformExp ι external hn odd cop hr j cj
  refine ⟨e,B,?_,hB⟩
  intro h Z hz
  have ht : 2*n ≤ r*2^h := le_trans (by omega : 2*n ≤ r) (Nat.le_mul_of_pos_right r (by positivity))
  have hm := (formula h Z hz).1
  exact ⟨hm,expInverseTranspose ι ci inj small ht hz (e Z) hm⟩

end Q473Plus.Exact.Words
