import Q484.Signed.IntegralCharpoly

namespace Q484.Signed
open Module

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {U V : Type*} [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup V] [Module ℚ_[p] V]

theorem integralBlocks_prod (f : Polynomial ℤ_[p]) (hf : f.Monic)
    (b : Basis (Fin (f.map (algebraMap ℤ_[p] ℚ_[p])).natDegree) ℚ_[p] U)
    (c : Basis ι ℚ_[p] V) (T : Module.End ℚ_[p] U) (R : Module.End ℚ_[p] V)
    {g : Polynomial ℤ_[p]}
    (hT : LinearMap.toMatrix b b T = factorCompanion _ (hf.map (algebraMap ℤ_[p] ℚ_[p])))
    (hR : IntegralBlocks p (LinearMap.toMatrix c c R) g) :
    IntegralBlocks p (LinearMap.toMatrix (b.prod c) (b.prod c) (T.prodMap R)) (f*g) := by
  have he : LinearMap.toMatrix (b.prod c) (b.prod c) (T.prodMap R) =
      Matrix.fromBlocks (LinearMap.toMatrix b b T) 0 0 (LinearMap.toMatrix c c R) := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> simp [LinearMap.toMatrix_apply]
  rw [he,hT]
  exact IntegralBlocks.cons f hf hR

theorem integralBlocks_adjoinRoot (f : Polynomial ℤ_[p]) (hf : f.Monic)
    (c : Basis ι ℚ_[p] V) (R : Module.End ℚ_[p] V) {g : Polynomial ℤ_[p]}
    (hR : IntegralBlocks p (LinearMap.toMatrix c c R) g) :
    ∃ κ : Type, ∃ _ : Fintype κ, ∃ _ : DecidableEq κ,
      ∃ b : Basis κ ℚ_[p] (AdjoinRoot (f.map (algebraMap ℤ_[p] ℚ_[p])) × V),
        IntegralBlocks p (LinearMap.toMatrix b b
          ((Algebra.lmul ℚ_[p] _ (AdjoinRoot.root (f.map (algebraMap ℤ_[p] ℚ_[p])))).prodMap R))
          (f*g) := by
  let B := AdjoinRoot.powerBasis (hf.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero
  refine ⟨Fin B.dim ⊕ ι, inferInstance, inferInstance, B.basis.prod c, ?_⟩
  refine integralBlocks_prod f hf B.basis c _ R ?_ hR
  rfl

end Q484.Signed
