import Q484.Readout.Det
import Q484.Readout.Hom
import Q484.Readout.Eval
import Q484.Readout.Tensor
import Q484.Readout.Projective

namespace Q484.Readout

open Matrix MvPolynomial

/-- L1328–1335. One rational tensor functional, independent of the place,
computes the cleared equation on the entire parameter space. -/
theorem exists_tensor_readout {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : MvPolynomial ι ℚ) (r : ℕ) (hr : f.totalDegree ≤ r) :
    ∃ c : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℚ,
      ∀ (K : Type) [Field K] [CharZero K] (τ : K) (U : Matrix ι ι K) (z : ι → K),
      (∑ w, (c w : K) * ∏ i, periodVector τ U z (w i)) = U.det ^ r * aeval z f := by
  let S : Matrix ι ι (MvPolynomial (Unit ⊕ ι ⊕ (ι × ι)) ℚ) :=
    Matrix.of fun i j => X (.inr (.inr (i, j)))
  let v : ι → MvPolynomial (Unit ⊕ ι ⊕ (ι × ι)) ℚ :=
    fun i => X (.inr (.inl i))
  have hS : ∀ i j, (S i j).IsHomogeneous 1 := fun i j => isHomogeneous_X _ _
  have hv : ∀ i, (v i).IsHomogeneous 1 := fun i => isHomogeneous_X _ _
  have hp := substitution_homogeneous f r (Fintype.card ι) S.det
    (fun i => -(S.adjugate *ᵥ v) i) hr (det_homogeneous S hS)
    (neg_adjugate_mulVec_homogeneous S v hS hv)
  obtain ⟨c, hc⟩ := homogeneous_word_expansion _ hp
  refine ⟨c, ?_⟩
  intro K _ _ τ U z
  have hmat : S.map (aeval (periodVector τ U z)) = U := by
    ext i j
    simp [S, periodVector]
  have hvec : (aeval (periodVector τ U z)) ∘ v = -(U *ᵥ z) := by
    funext i
    simp [v, periodVector]
  have hdeg : (f.map (algebraMap ℚ K)).totalDegree ≤ r :=
    by
      unfold totalDegree
      rw [support_map_of_injective f (algebraMap ℚ K).injective]
      exact hr
  rw [← hc K (periodVector τ U z), aeval_readoutPoly, hmat, hvec,
    Q484.Criterion.readout_neg_mulVec _ _ _ _ hdeg, eval_map]
  rfl

end Q484.Readout

