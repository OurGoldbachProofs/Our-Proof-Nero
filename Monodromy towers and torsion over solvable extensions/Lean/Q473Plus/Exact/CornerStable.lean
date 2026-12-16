import Q473Plus.Exact.StableLogAlgebra
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
theorem corner_stable [CompactSpace H] (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) :
    ∃ S : Submodule ℚ_[p] (CornerEnd P),
      (∀ᶠ n in atTop, Submodule.span ℚ_[p]
        ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S) ∧
      ∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S := by
  let D := fun n => (Subgroup.derivedSeries H n).topologicalClosure
  have dec : Antitone D := fun _ _ h => closedLevel_anti H h
  obtain ⟨S,eq,closed⟩ := stable_log_algebra (operator_radius p (CornerEnd P))
    (cornerRepresentation H P proj comm) D dec (corner_shrink H P proj comm fixes)
  refine ⟨S,?_,closed⟩
  filter_upwards [eq] with n hn
  rw [← hn]
  apply congrArg (Submodule.span ℚ_[p])
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨g⁻¹,(D n).inv_mem hg,?_⟩
    simp only [Function.comp_apply,cornerRepresentation,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv]
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g⁻¹,(D n).inv_mem hg,rfl⟩
end Q473Plus.Exact
