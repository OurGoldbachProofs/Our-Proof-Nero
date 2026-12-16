import Q484.Readout.ConstantDen
import Q484.Local.LiftEnvelope
import Q484.Local.JetEnvelope

open Q484.Local MvPolynomial
namespace Q484.Projection

variable {K I W : Type} [Field K] [NumberField K] [Finite W]

/-- A fixed finite family has a joint coefficient bound over every number field extension. -/
theorem ggkCoefficients (P : W → MvPolynomial I K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      jointEnvelope (K := F) (fun z => ∃ w m,
        (MvPolynomial.map (algebraMap K F) (P w)).coeff m = z) B := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨n, hn, hclear⟩ := Q484.Readout.constantDen P
  let f := fun t : (K →+* ℂ) × (Σ w : W, ↥(P w).support) =>
    ‖t.1 ((P t.2.1).coeff t.2.2.val)‖
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  refine ⟨Real.log n + Real.log (max 1 (max 0 M)),
    add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn) : (1 : ℝ) ≤ n))
      (Real.log_nonneg (le_max_left _ _)), ?_⟩
  intro F _ _ _
  apply principal_joint_envelope _ n hn.ne' (max 0 M)
  · rintro _ ⟨w, m, rfl⟩
    rw [coeff_map]
    by_cases hm : m ∈ (P w).support
    · exact hclear F w m hm
    · rw [notMem_support_iff.mp hm, map_zero]
      exact fun _ _ => ⟨0, by rw [mul_zero, map_zero]⟩
  · rintro _ ⟨w, m, rfl⟩ σ
    rw [coeff_map]
    by_cases hm : m ∈ (P w).support
    · exact le_trans (hM (show f (σ.comp (algebraMap K F), ⟨w, ⟨m, hm⟩⟩) ∈
        Set.range f from ⟨_, rfl⟩)) (le_max_right _ _)
    · rw [notMem_support_iff.mp hm, map_zero, map_zero, norm_zero]
      exact le_max_left _ _

theorem ggkJetEnvelope [Fintype I] (P : W → MvPolynomial I K) (d : ℕ)
    (hd : ∀ w, (P w).totalDegree ≤ d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (x : I → F) (H : ℝ), jointEnvelope (K := F) (fun z => ∃ i, x i = z) H →
      jointEnvelope (K := F) (fun z => ∃ w, eval x (MvPolynomial.map (algebraMap K F) (P w)) = z)
        (B + H * d + Real.log (((d : ℝ) + 1) ^ Fintype.card I)) := by
  obtain ⟨B, hB, hc⟩ := ggkCoefficients P
  refine ⟨B, hB, ?_⟩
  intro F _ _ _ x H hx
  refine jetEnvelope (fun w => MvPolynomial.map (algebraMap K F) (P w)) x _ d B H
    ?_ (hc F) hx (fun _ hz => hz)
  intro w
  unfold totalDegree
  rw [support_map_of_injective (P w) (algebraMap K F).injective]
  exact hd w

end Q484.Projection
