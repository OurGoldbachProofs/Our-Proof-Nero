import Q473Plus.Exact.RadicalPresentation
import Q473Plus.Exact.FreeDynkin
open Set Module Matrix Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

open Filter NormedSpace Q473Plus.Cad
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
theorem radical_from_free_lie [CompactSpace H] {I : Type} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (W i))
    (cover : ⨆ i, W i = ⊤)
    (ref : FreeLieReferences p) :
    ∃ (P : Module.End ℚ_[p] (N → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → N → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∃ S : Submodule ℚ_[p] (CornerEnd P),
      (∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S) ∧
      S ≤ commSpace (p := p) (A := CornerEnd P) S ∧
      (∃ T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)),
        T.toSubmodule = S.map (cornerEval P).toLinearMap ∧ LieAlgebra.HasTrivialRadical ℚ_[p] T) ∧
      ∀ᶠ n in atTop, Submodule.span ℚ_[p]
        ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S ∧
        (integralCoinvariants H n).map integralInclusion =
        Submodule.span ℤ_[p] (Set.range f) ⊔
        actionLattice (Submodule.span ℤ_[p] (cornerLog H P proj '' closedLevel H n))
          (Submodule.map (P.restrictScalars ℤ_[p]) Lat) := by
  apply radical_presentation H W simple cover
  intro P
  exact free_dynkin _ _ (fun _ _ => rfl) ref
end Q473Plus.Exact
