import Q484.AddChange.IdealEnvelope
import Q484.Smooth.SimplexMass
import Q484.Local.PlaceProduct

namespace Q484.PositiveSection
open Q484.AddChange Q484.Local Q484.Smooth NumberField
open scoped NumberField

theorem movingJointIdeal {I V K : Type*} [Field K] [NumberField K]
    (p : I → MvPolynomial V K) (D : Ideal (𝓞 K)) (hD : D ≠ ⊥) (B : ℝ)
    (hclear : ∀ i a, IdealClears D ((p i).coeff a))
    (hmass : ∀ (τ : K →+* ℂ) i, simplexMass (MvPolynomial.map τ (p i)) ≤ B) :
    jointEnvelope (K := K) (fun z => ∃ i a, (p i).coeff a = z)
      (normalizedLogNorm D + Real.log (max 1 B)) := by
  classical
  have hc : coefficientCost (∅ : Finset (FinitePlace K)) (fun _ => 0)
      (fun _ => Real.log (max 1 B)) = Real.log (max 1 B) := by
    simp only [coefficientCost, Finset.sum_empty, zero_add, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul]
  rw [← hc]
  refine ideal_joint_envelope D hD _ ?_ _ (fun _ => Real.log_nonneg (le_max_left _ _)) ?_
  · rintro _ ⟨i,a,rfl⟩
    exact hclear i a
  · rintro v _ ⟨i,a,rfl⟩
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    have h := simplexMass_partial (MvPolynomial.map v.embedding (p i)) {a}
    rw [Finset.sum_singleton, MvPolynomial.coeff_map] at h
    exact h.trans ((hmass v.embedding i).trans (le_max_right _ _))

end Q484.PositiveSection
