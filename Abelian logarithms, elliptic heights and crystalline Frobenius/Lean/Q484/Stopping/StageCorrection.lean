import Q484.Stopping.Space
import Q484.Stopping.PivotCorrection

namespace Q484.Stopping

variable {κ I : Type*} [Fintype κ] [Fintype I] [DecidableEq I]

noncomputable def rowMap (f : I → κ → ℤ) : (κ → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi (fun i => integralForm ℂ (f i))

/-- Correct simultaneous integral equations at an actual stage. The initial
equations vanish exactly and each additional equation was small at admission. -/
theorem stage_correction (S : Set (κ → ℤ)) (h : κ → ℂ) (H : ℕ → ℤ)
    (ε : ℕ → ℝ) (j : ℕ) (f : I → κ → ℤ)
    (hf : ∀ i, f i ∈ stageForms S h H ε j)
    (hs : ∀ g ∈ S, integralForm ℂ g h = 0)
    (hspan : ∀ g ∈ stageForms S h H ε j,
      integralForm ℂ g ∈ Submodule.span ℂ (Set.range (fun i => integralForm ℂ (f i))))
    (E : (I → ℂ) →ₗ[ℂ] (κ → ℂ)) (A : Matrix I I ℂ)
    (hTE : ∀ y, rowMap f (E y) = A.mulVec y)
    (hE : ∀ y, ‖E y‖ ≤ ‖y‖) (hA : 1 ≤ ‖A.det‖)
    (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (he : ∀ l < j, ε l ≤ δ)
    (hadj : ∀ i l, ‖A.adjugate i l‖ ≤ R) :
    ∃ v ∈ equationSpace ℂ (stageForms S h H ε j), ‖h - v‖ ≤ Fintype.card I * (R * δ) := by
  refine pivot_correction _ (rowMap f) E A h R δ ?_ hTE hE hA hR hadj ?_
  · intro v hv
    apply (equationSpace_iff _ _ _).mpr
    intro g hg
    let N : Submodule ℂ ((κ → ℂ) →ₗ[ℂ] ℂ) :=
      { carrier := {p | p v = 0}
        zero_mem' := rfl
        add_mem' := by
          intro a b ha hb
          change a v = 0 at ha
          change b v = 0 at hb
          change a v + b v = 0
          rw [ha,hb,add_zero]
        smul_mem' := by
          intro c a ha
          change a v = 0 at ha
          change c • a v = 0
          rw [ha,smul_zero] }
    have hsub : Submodule.span ℂ (Set.range (fun i => integralForm ℂ (f i))) ≤ N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun hv i
    exact hsub (hspan g hg)
  · apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i
    change ‖integralForm ℂ (f i) h‖ ≤ δ
    rcases hf i with hm | ⟨l,hl,_,heval⟩
    · rw [hs _ hm,norm_zero]
      exact hδ
    · exact heval.le.trans (he l hl)

end Q484.Stopping
