import Q473Plus.Exact.FormalCorrespondence

namespace Q473Plus.Exact
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A]

theorem matchDynkinTerms (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (product : A → A → ℕ → A)
    (low : A → A → FormalMultilinearSeries ℚ_[p] ℚ_[p] A)
    (terms : ∀ n, ∃ w : List (DynkinTerm n), ∀ x y (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A),
      Q.coeff 0 = 0 →
      (expSeries ℚ_[p] A).comp Q = coefficientSeries ℚ_[p] (product x y) →
      Q.coeff n = (low x y).coeff n + (w.map fun t => t.value B x y).sum) :
    formalWordIdentity B product low := by
  choose w hw using terms
  refine ⟨fun n => (w n).length,fun n => (w n).get,?_⟩
  intro x y R hz he n
  have h := hw n x y (R+low x y) hz he
  change R.coeff n + (low x y).coeff n = _ at h
  rw [add_comm (R.coeff n)] at h
  rw [add_left_cancel h]
  rw [← List.sum_ofFn]
  have eq : List.ofFn (fun i : Fin (w n).length => ((w n).get i).value B x y) =
      (w n).map (fun t => t.value B x y) := by
    change List.ofFn ((fun t : DynkinTerm n => t.value B x y) ∘ (w n).get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [eq]

end Q473Plus.Exact
