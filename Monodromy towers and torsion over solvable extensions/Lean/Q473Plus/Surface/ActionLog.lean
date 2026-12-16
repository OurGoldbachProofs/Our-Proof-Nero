import Q473Plus.Surface.TransposeLog
import Q473Plus.Surface.ExpAction

namespace Q473Plus.Surface
open NormedSpace Matrix Q473Plus.Cad Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A H : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [ContinuousSMul ℤ_[p] A] [Group H]

theorem surface_action_log (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ι : Matrix (Fin 4) (Fin 4) ℤ_[p] →ₗ[ℤ_[p]] A) (inj : Function.Injective ι)
    (ρ : H →* Aˣ) (U : Subgroup Aˣ)
    (lower : U ≤ ρ.range.topologicalClosure)
    (upper : ρ.range.topologicalClosure ≤ U ⊔ Subgroup.center Aˣ)
    (D t c a b : ℤ_[p]) (r : ℕ) (pos : 0 < r)
    (small : ∀ x ∈ (scaledF D t c a b p r).map ι,
      x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ (scaledF D t c a b p r).map ι, matrixLog hr (exp x) = x)
    (mem : ∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ (scaledF D t c a b p r).map ι, exp x = g.val)
    (n : ℕ) (M : Submodule ℤ_[p] (Matrix (Fin 4) (Fin 4) ℤ_[p]))
    (inc : closedLayer U (n+1) ≤ U)
    (image : (fun g : Aˣ => matrixLog hr g.val) '' (closedLayer U (n+1) : Set Aˣ) =
      (M.map ι : Set A))
    (e : (Fin 4 → ℤ_[p]) →+ (Fin 4 → ℚ_[p])) (ce : Continuous e)
    (ie : Function.Injective e)
    (act : (Fin 4 → ℤ_[p]) → A →L[ℚ_[p]] (Fin 4 → ℚ_[p]))
    (powers : ∀ X N (k : ℕ), act X ((ι N)^k) = e (N^k *ᵥ X)) :
    ∃ log : Subgroup.derivedSeries H (n+1) → Matrix (Fin 4) (Fin 4) ℤ_[p],
      Submodule.span ℤ_[p] (Set.range log) = M ∧
      ∀ i X Y, act X (ρ (i.val⁻¹)).val = e Y →
      ∃ f : ℕ → Fin 4 → ℤ_[p], HasSum f (Y - X - log i *ᵥ X) ∧
        ∀ k : ℕ, (Nat.factorial (k+2) : ℤ_[p]) • f k = (log i)^(k+2) *ᵥ X := by
  obtain ⟨l,span,eq⟩ := transpose_log hr ι inj ρ U lower upper _ small left mem n M inc image
  refine ⟨l,span,?_⟩
  intro i X Y val
  obtain ⟨hl,ex⟩ := eq i
  apply integral_exp_action _ (small _ ⟨_,hl,rfl⟩) (l i) _ X Y e ce ie (act X)
    (powers X (l i)) (by rw [ex,val])
  obtain ⟨N,_,en⟩ := hl
  change (p : ℤ_[p])^r • N = l i at en
  refine ⟨(p : ℤ_[p])^(r-1) • N,?_⟩
  rw [← en,smul_smul,← pow_succ',Nat.sub_add_cancel pos]

end Q473Plus.Surface
