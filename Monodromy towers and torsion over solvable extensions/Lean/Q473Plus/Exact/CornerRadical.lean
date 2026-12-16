import Q473Plus.Exact.TowerRadical
import Q473Plus.Exact.CornerSimple
import Q473Plus.Exact.TowerPerfect
import Q473Plus.Exact.StableLogAlgebra
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable local instance cornerModule : Module ℤ_[p] (CornerEnd P) :=
  Module.compHom (CornerEnd P) (algebraMap ℤ_[p] ℚ_[p])
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem corner_radical [CompactSpace H] (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x)
    {I : Type} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (W i)) (cover : ⨆ i, W i = ⊤)
    (B : CornerEnd P →ₗ[ℤ_[p]] CornerEnd P →ₗ[ℤ_[p]] CornerEnd P)
    (br : ∀ x y, B x y = x*y-y*x)
    (formula : formalDynkin (operator_radius p (CornerEnd P)) B) :
    ∃ S : Submodule ℚ_[p] (CornerEnd P),
      (∀ᶠ n in atTop, Submodule.span ℚ_[p]
        ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S) ∧
      (∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S) ∧ S ≤ commSpace (p := p) (A := CornerEnd P) S ∧
      ∃ T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)),
        T.toSubmodule = S.map (cornerEval P).toLinearMap ∧ LieAlgebra.HasTrivialRadical ℚ_[p] T := by
  let D := fun n => (Subgroup.derivedSeries H n).topologicalClosure
  have dec : Antitone D := fun _ _ h => closedLevel_anti H h
  obtain ⟨S,eq,closed⟩ := stable_log_algebra (operator_radius p (CornerEnd P))
    (cornerRepresentation H P proj comm) D dec (corner_shrink H P proj comm fixes)
  have step (n : ℕ) : D (n+1) ≤ (⁅D n,D n⁆ : Subgroup H).topologicalClosure := by
    unfold D
    rw [Subgroup.derivedSeries_succ]
    exact Subgroup.topologicalClosure_mono (Subgroup.commutator_mono
      (Subgroup.le_topologicalClosure _) (Subgroup.le_topologicalClosure _))
  have perfect := tower_perfect (operator_radius p (CornerEnd P)) B br formula
    (cornerRepresentation H P proj comm) ((cornerAction_continuous H P).comp continuous_inv)
    D (fun _ => isClosed_closure) step (corner_shrink H P proj comm fixes) S closed eq
  obtain ⟨J,Y,decY,simpleY⟩ := corner_simple H P proj comm W simple cover
  letI : Algebra ℚ (CornerEnd P) := Algebra.restrictScalars ℚ ℚ_[p] (CornerEnd P)
  have rad := tower_radical (operator_radius p (CornerEnd P)) (cornerEval P)
    (cornerRepresentation H P proj comm) D (fun n => Subgroup.is_normal_topologicalClosure _)
    (corner_shrink H P proj comm fixes) Y decY simpleY S perfect eq
  refine ⟨S,?_,closed,perfect,rad⟩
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
