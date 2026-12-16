import Q484.CrystalFull.ManyRead
import Q484.Crystal.TensorLift
namespace Q484.CrystalFull
open Q484.Crystal
noncomputable section
variable {σ : Type}

abbrev ScalarWords (σ : Type) (h : ℕ) := Fin (2*h) → Option (Letter σ)

/-- Restrict the ordered tensor to words containing no scalar letter. -/
def scalarProjection (σ : Type) (h : ℕ) :
    (ScalarWords σ h → ℂ) →ₗ[ℂ] (Words σ h → ℂ) where
  toFun x w := x (some ∘ w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalarProjection_power (h : ℕ) (τ : ℂ) (F : Frame ℂ) (A : σ → Frame ℂ) :
    scalarProjection σ h (tensorPower (2*h) (fun i => Option.elim i τ (pairEntry F A))) =
      pairColumn h F A := rfl

theorem many_scalar_readout (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    ∃ n : ℕ, ∀ h ≥ n, ∃ R : (ScalarWords σ h → ℂ) →ₗ[ℂ] ℂ,
      ∀ (τ : ℂ) (F : Frame ℂ) (A : σ → Frame ℂ), F.det ≠ 0 →
        R (tensorPower (2*h) (fun i => Option.elim i τ (pairEntry F A))) =
        F.det ^ h * MvPolynomial.aeval
          (Q484.JointCrystal.manyEntries Empty.elim (fun i => F⁻¹ * A i)) p := by
  obtain ⟨n,hn⟩ := many_readout p
  refine ⟨n,fun h hh => ?_⟩
  obtain ⟨R,hR⟩ := hn h hh
  exact ⟨R.comp (scalarProjection σ h),fun _ F A hf => hR F A hf⟩

end
end Q484.CrystalFull
