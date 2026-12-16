import Q484.Readout.ConstantDen
import Q484.Readout.FlowUniform
import Q484.Local.LiftEnvelope

namespace Q484.PositiveSection
open Q484.Readout Q484.Smooth Q484.Local MvPolynomial

theorem zeroJetBaseChange {K I : Type} [Field K] [NumberField K] [Fintype I] {l : ℕ}
    (W : Fin l → I → MvPolynomial I K) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      jointEnvelope (K := F) (fun z => ∃ i j a,
        (MvPolynomial.map (algebraMap K F) (W i j)).coeff a = z) H := by
  classical
  obtain ⟨c,hc,hclear⟩ := constantDen (fun t : Fin l × I => W t.1 t.2)
  obtain ⟨B,hB,harch⟩ := flowUniform W
  refine ⟨Real.log c + Real.log (max 1 B),
    add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c from hc)))
      (Real.log_nonneg (le_max_left _ _)), ?_⟩
  intro F _ _ _
  apply principal_joint_envelope _ c hc.ne' B
  · rintro _ ⟨i,j,a,rfl⟩
    rw [coeff_map]
    by_cases ha : a ∈ (W i j).support
    · exact hclear F (i,j) a ha
    · rw [notMem_support_iff.mp ha, map_zero]
      intro x _
      exact ⟨0, by rw [map_zero, mul_zero]⟩
  · rintro _ ⟨i,j,a,rfl⟩ ψ
    have h := simplexMass_partial (MvPolynomial.map (ψ.comp (algebraMap K F)) (W i j)) {a}
    rw [Finset.sum_singleton, coeff_map] at h
    rw [coeff_map]
    exact h.trans (harch _ i j)

end Q484.PositiveSection
