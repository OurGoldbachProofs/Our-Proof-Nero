import Q473Plus.Surface.Continuous

namespace Q473Plus.Surface
open NormedSpace Q473Plus.Cad Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A H : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [ContinuousSMul ℤ_[p] A] [Group H]

theorem transpose_log (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ι : Matrix (Fin 4) (Fin 4) ℤ_[p] →ₗ[ℤ_[p]] A) (inj : Function.Injective ι)
    (ρ : H →* Aˣ) (U : Subgroup Aˣ)
    (lower : U ≤ ρ.range.topologicalClosure)
    (upper : ρ.range.topologicalClosure ≤ U ⊔ Subgroup.center Aˣ)
    (T : Submodule ℤ_[p] (Matrix (Fin 4) (Fin 4) ℤ_[p]))
    (small : ∀ x ∈ T.map ι, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ T.map ι, matrixLog hr (exp x) = x)
    (mem : ∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ T.map ι, exp x = g.val)
    (n : ℕ) (M : Submodule ℤ_[p] (Matrix (Fin 4) (Fin 4) ℤ_[p]))
    (inc : closedLayer U (n+1) ≤ U)
    (image : (fun g : Aˣ => matrixLog hr g.val) '' (closedLayer U (n+1) : Set Aˣ) =
      (M.map ι : Set A)) :
    ∃ log : Subgroup.derivedSeries H (n+1) → Matrix (Fin 4) (Fin 4) ℤ_[p],
      Submodule.span ℤ_[p] (Set.range log) = M ∧
      ∀ i, log i ∈ T ∧ exp (ι (log i)) = (ρ (i.val⁻¹)).val := by
  have fg : T.FG := IsNoetherian.noetherian _
  have ct := continuous_lattice_log hr _ (fg.map ι) small left U (fun g => (mem g).mp)
  obtain ⟨l,eq,span⟩ := integral_derived_log hr ι inj ρ U lower upper n M (ct.mono inc) image
  refine ⟨fun i => l i⁻¹,?_,?_⟩
  · have ran : Set.range (fun i => l i⁻¹) = Set.range l := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i⁻¹,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨i⁻¹,congrArg l (Subtype.ext (inv_inv i.val))⟩
    rw [ran,span]
  · intro i
    have hi : ρ (i⁻¹).val ∈ closedLayer U (n+1) := by
      rw [← central_closed_layers lower upper,← closed_derived_image]
      exact Subgroup.le_topologicalClosure _ ⟨_,(i⁻¹).property,rfl⟩
    obtain ⟨x,hx,ex⟩ := (mem _).mp (inc hi)
    have e : ι (l i⁻¹) = x := by rw [eq,← ex,left x hx]
    obtain ⟨m,hm,em⟩ := hx
    exact ⟨show l i⁻¹ ∈ T from (inj (em.trans e.symm)) ▸ hm, (congrArg exp e).trans ex⟩

end Q473Plus.Surface

