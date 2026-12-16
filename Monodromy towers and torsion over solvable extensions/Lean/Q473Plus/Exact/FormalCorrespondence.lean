import Q473Plus.Exact.ExpConvolution
import Q473Plus.Exact.LowTerms
import Q473Plus.Exact.DynkinChart

namespace Q473Plus.Exact
open Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [CompleteSpace A]

def formalWordIdentity (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (product : A → A → ℕ → A)
    (low : A → A → FormalMultilinearSeries ℚ_[p] ℚ_[p] A) : Prop :=
  ∃ (count : ℕ → ℕ) (words : ∀ n, Fin (count n) → DynkinTerm n),
    ∀ x y (R : FormalMultilinearSeries ℚ_[p] ℚ_[p] A),
      (R + low x y).coeff 0 = 0 →
      (expSeries ℚ_[p] A).comp (R + low x y) = coefficientSeries ℚ_[p] (product x y) →
      ∀ n, R.coeff n = ∑ i, (words n i).value B x y

theorem formalCorrespondence (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (product : A → A → ℕ → A)
    (low : A → A → FormalMultilinearSeries ℚ_[p] ℚ_[p] A)
    (f l : A × A → A) (hf : f 0 = 1)
    (prod : ∀ x y, HasFPowerSeriesAt (fun t : ℚ_[p] => f (t • (x,y)))
      (coefficientSeries ℚ_[p] (product x y)) 0)
    (lo : ∀ x y, HasFPowerSeriesAt (fun t : ℚ_[p] => l (t • (x,y))) (low x y) 0)
    (identity : formalWordIdentity B product low)
    (F : FormalMultilinearSeries ℚ_[p] (A × A) A)
    (expansion : ∀ᶠ z in 𝓝 (0 : A × A),
      HasSum (fun n => F n fun _ => z) (matrixLog hr (f z) - l z)) :
    dynkinExpansion B F := by
  obtain ⟨count,words,hw⟩ := identity
  refine ⟨count,words,?_⟩
  intro x y n
  have h := lineSeries F (fun z => matrixLog hr (f z) - l z) expansion (x,y)
  have eq := recoverFormal hr (fun t : ℚ_[p] => f (t • (x,y)))
    (fun t : ℚ_[p] => l (t • (x,y))) (by rw [zero_smul,hf]) _ _ _ (prod x y) h (lo x y)
  have ans := hw x y _ eq.1 eq.2 n
  simpa only [FormalMultilinearSeries.coeff,FormalMultilinearSeries.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    Pi.one_apply,one_smul] using ans

end Q473Plus.Exact
