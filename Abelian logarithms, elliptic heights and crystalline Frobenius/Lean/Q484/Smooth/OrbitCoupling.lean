import Q484.Smooth.OrbitShift

namespace Q484.Smooth

theorem orbitCoupling {I K : Type*} [Field K] [Fintype I] [DecidableEq I]
    (Z : Matrix I I K) (τ : K →+* ℂ) (P T U : Matrix I I ℂ)
    {J loss s r : ℕ} (hj : 0 < J)
    (ht : J * (P - T).rank ≤ loss) (hl : loss ≤ J * s)
    (hu : (T - U).rank ≤ r)
    {B ε : ℝ} (hb : ∀ i j, ‖U i j‖ ≤ B)
    (he : ∀ i j, ‖τ (Z i j) - P i j‖ ≤ ε) :
    ∃ L E : Matrix I I ℂ, Z.map τ = U + L + E ∧
      L.rank ≤ s + r ∧ (∀ i j, ‖U i j‖ ≤ B) ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  refine ⟨(P - T) + (T - U),Z.map τ - P,by abel,?_,hb,he⟩
  exact (Q484.Tensor.rankSumBound _ _).trans
    (Nat.add_le_add (Nat.le_of_mul_le_mul_left (ht.trans hl) hj) hu)

end Q484.Smooth
