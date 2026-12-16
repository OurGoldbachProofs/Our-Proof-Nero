import Q484.Projection.GGKCoefficients
import Q484.AddChange.LetterSum

namespace Q484.Local
open MvPolynomial Finset
variable {K σ W : Type} [Field K] [NumberField K] [Fintype σ]

theorem otherPolynomials [Finite W] (P : W → MvPolynomial σ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (x : σ → F) (H : ℝ), 0 ≤ H → jointEnvelope (K := F) (fun z => ∃ i, x i = z) H →
        jointEnvelope (K := F) (fun z => ∃ w, aeval x (P w) = z) (C * (1 + H)) := by
  classical
  let _ := Fintype.ofFinite W
  let d := univ.sup fun w => (P w).totalDegree
  obtain ⟨B,hB,h⟩ := Q484.Projection.ggkJetEnvelope P d
    (fun w => Finset.le_sup (f := fun v => (P v).totalDegree) (mem_univ w))
  let A := Real.log (((d : ℝ) + 1) ^ Fintype.card σ)
  have ha : 0 ≤ A := Real.log_nonneg (one_le_pow₀ (by simp))
  refine ⟨B + d + A, by positivity, ?_⟩
  intro F _ _ _ x H hH hx
  refine (h F x H hx).mono ?_ ?_
  · rintro _ ⟨w,rfl⟩
    refine ⟨w, ?_⟩
    rw [← eval₂_eq_eval_map, ← aeval_def]
  · change B + H * d + A ≤ (B + d + A) * (1 + H)
    nlinarith [mul_nonneg hB hH, mul_nonneg ha hH, Nat.cast_nonneg (α := ℝ) d]

theorem otherPolynomial (f : MvPolynomial σ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (x : σ → F) (H : ℝ), 0 ≤ H → jointEnvelope (K := F) (fun z => ∃ i, x i = z) H →
        jointEnvelope (K := F) (fun z => aeval x f = z) (C * (1 + H)) := by
  obtain ⟨C,hC,h⟩ := otherPolynomials (fun _ : Unit => f)
  refine ⟨C,hC,?_⟩
  intro F _ _ _ x H hH hx
  exact (h F x H hH hx).mono (fun _ hz => ⟨(),hz⟩) le_rfl

end Q484.Local


