import Q484.Signed.CyclotomicLayerConj

namespace Q484.Signed

theorem cyclotomic_tate_natural (p : ℕ) {D : Type*} [Group D] (tower : ℕ → Subgroup D)
    (L : Type*) [AddCommGroup L] [DistribMulAction D L]
    [TopologicalSpace D] [ContinuousMul D] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [ContinuousSMul D L] [∀ i, (tower i).Normal]
    {J R : Type*} [AddCommGroup J] [SMul R J]
    (proj : ∀ n, J →+ kummerLayer p tower L n)
    (f : ∀ n, kummerLayer p tower L n →+ kummerLayer p tower L n →+ ZMod (p ^ n))
    (γ : D) (u : R)
    (invariant : ∀ n v w, f n (cyclotomicLayerConj p tower L γ n v)
      (cyclotomicLayerConj p tower L γ n w) = f n v w)
    (equiv : ∀ n j, proj n (u • j) = (cyclotomicLayerConj p tower L γ n).symm (proj n j)) :
    ∀ n j w, f n (proj n j) (cyclotomicLayerConj p tower L γ n w) =
      f n (proj n (u • j)) w := by
  intro n j w
  rw [equiv n j]
  have h := invariant n ((cyclotomicLayerConj p tower L γ n).symm (proj n j)) w
  rw [AddEquiv.apply_symm_apply] at h
  exact h

end Q484.Signed
