import Q484.FourierCut.FamilyMap

namespace Q484.FourierCut
open Q484.Tubes

theorem family_compact {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (u : V) :
    ∃ S : Set (Fin n → ℂ), IsCompact S ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ∀ (N : ℕ) (x : Fin n → Fin N), familyLift e t u ((a : ℂ), complexify (gridPoint x)) ∈ S := by
  let f : ℝ × (Fin n → ℝ) → (Fin n → ℂ) :=
    fun z => familyLift e t u ((z.1 : ℂ), complexify z.2)
  have hf : Continuous f := by
    exact (familyLift e t u).continuous.comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (continuous_pi fun i => Complex.continuous_ofReal.comp
          ((continuous_apply i).comp continuous_snd)))
  refine ⟨f '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin n → ℝ) 1),
    (isCompact_Icc.prod isCompact_Icc).image hf, ?_⟩
  intro a ha N x
  exact ⟨(a, gridPoint x), ⟨ha, fun i => (gridPoint_mem x i).1,
    fun i => (gridPoint_mem x i).2.le⟩, rfl⟩

end Q484.FourierCut
