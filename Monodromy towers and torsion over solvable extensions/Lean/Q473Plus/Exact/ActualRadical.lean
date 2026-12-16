import Q473Plus.Exact.ActualImage
open Set Module Matrix Filter
namespace Q473Plus.Exact
open Q473.Main Q473.PrimeBridge Q473.Variety Q473.ModelBridge Q473Plus.Cad NormedSpace
variable {dimA d : ℕ} (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime] (i : Member dimA d)
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
theorem actual_radical (faltings : DualTateSemisimplicity) (ref : FreeLieReferences p) :
    ∃ (P : Module.End ℚ_[p] ((Fin (2*dimA)) → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → (Fin (2*dimA)) → ℚ_[p]),
      (∀ g x, P (rationalTranspose (actualImage analytic p i) g x) = rationalTranspose (actualImage analytic p i) g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel (actualImage analytic p i) n, ∀ x, rationalTranspose (actualImage analytic p i) g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel (actualImage analytic p i) n, rationalTranspose (actualImage analytic p i) g x = x) → P x = x) ∧
      differencesOn (rationalTranspose (actualImage analytic p i)) (LinearMap.range (integralInclusion (p := p) (ι := Fin (2*dimA)))) (⋂ n, closedLevel (actualImage analytic p i) n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∃ S : Submodule ℚ_[p] (CornerEnd P),
      (∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S) ∧
      S ≤ commSpace (p := p) (A := CornerEnd P) S ∧
      (∃ T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)),
        T.toSubmodule = S.map (cornerEval P).toLinearMap ∧ LieAlgebra.HasTrivialRadical ℚ_[p] T) ∧
      ∀ᶠ n in atTop, Submodule.span ℚ_[p]
        ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction (actualImage analytic p i) P) '' closedLevel (actualImage analytic p i) n) = S ∧
        (integralCoinvariants (actualImage analytic p i) n).map integralInclusion =
        Submodule.span ℤ_[p] (Set.range f) ⊔
        actionLattice (Submodule.span ℤ_[p] (cornerLog (actualImage analytic p i) P proj '' closedLevel (actualImage analytic p i) n))
          (Submodule.map (P.restrictScalars ℤ_[p]) (LinearMap.range (integralInclusion (p := p) (ι := Fin (2*dimA))))) := by
  letI := compact_actual analytic p i
  exact radical_from_free_lie (actualImage analytic p i)
    (fun W : {W // simpleUnder (transposeDual (actualImage analytic p i)) ⊤ W} => W.val)
    (fun W => W.property) (actual_cover analytic p i faltings) ref
end Q473Plus.Exact
