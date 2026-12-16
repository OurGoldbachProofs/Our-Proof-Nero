import Q473Plus.Exact.CornerEquiv
import Mathlib.Algebra.Lie.CartanCriterion
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
local instance cornerTower : IsScalarTower ℤ_[p] ℚ_[p] (CornerEnd P) := by
    constructor
    intro c a x
    change ((c : ℚ_[p]) * a) • x = (c : ℚ_[p]) • a • x
    rw [mul_smul]
def HasPeriodicScale {A W : Type} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedRing W] [NormedAlgebra ℚ_[p] W] [Module ℤ_[p] W]
    [IsScalarTower ℤ_[p] ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    (S : Submodule ℚ_[p] W) (E : A ≃ₗ[ℚ_[p]] S) (M : ℕ → Submodule ℤ_[p] W) : Prop :=
    ∃ (d : ℕ → SimpleIndex ℚ_[p] A → ℤ) (F : ℕ → Submodule ℤ_[p] S),
      Finite (Set.range F) ∧
      (∀ᶠ n in atTop, M n =
        ((F n).map (depthScale E (d n))).map (S.subtype.restrictScalars ℤ_[p])) ∧
      ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, F (n+q) = F n) ∧
        ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
          ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n
def CornerPeriodic (S : Submodule ℚ_[p] (CornerEnd P)) : Prop :=
  ∃ (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
    (_semi : LieAlgebra.IsSemisimple ℚ_[p] T) (_fin : Fintype (SimpleIndex ℚ_[p] T))
    (E : ↥T ≃ₗ[ℚ_[p]] S), (∀ x : T, cornerEval P (E x).val = x.val) ∧
    HasPeriodicScale (p := p) (W := CornerEnd P) (A := ↥T) S E (cornerIntegral H P)
theorem corner_period [CompactSpace H] (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x)
    (ref : FreeLieReferences p)
    (S : Submodule ℚ_[p] (CornerEnd P))
    (rad : ∃ T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)),
        T.toSubmodule = S.map (cornerEval P).toLinearMap ∧ LieAlgebra.HasTrivialRadical ℚ_[p] T)
    (span : ∀ᶠ n in atTop, Submodule.span ℚ_[p]
      ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S) :
    CornerPeriodic H P S := by
  classical
  obtain ⟨T,eqT,radT⟩ := rad
  letI := radT
  letI : LieAlgebra.IsSemisimple ℚ_[p] T := inferInstance
  letI : Finite (SimpleIndex ℚ_[p] T) := atom_finite
  letI := Fintype.ofFinite (SimpleIndex ℚ_[p] T)
  letI : IsUltrametricDist (CornerEnd P) := operator_ultra (p := p) (V := LinearMap.range P)
  letI : Module.IsTorsionFree ℤ_[p] (CornerEnd P) :=
    Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] (CornerEnd P)
  letI : ContinuousSMul ℤ_[p] (CornerEnd P) := by
    constructor
    change Continuous (fun z : ℤ_[p] × CornerEnd P => (z.1 : ℚ_[p]) • z.2)
    exact (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  letI : NonarchimedeanAddGroup (CornerEnd P) :=
    lattice_nonarch (operatorBracket p (CornerEnd P)) (fun _ _ => rfl)
  let a := cornerRepresentation H P proj comm
  have ca : Continuous a := (cornerAction_continuous H P).comp continuous_inv
  have eq (n : ℕ) : (matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n = 
      ((matrixLog (operator_radius p (CornerEnd P)) ∘ a) '' (towerGroup H n : Set H)) := by
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      refine ⟨g⁻¹,(towerGroup H n).inv_mem hg,?_⟩
      change matrixLog _ (cornerAction H P (g⁻¹)⁻¹) = _
      rw [inv_inv];rfl
    · rintro ⟨g,hg,rfl⟩
      exact ⟨g⁻¹,(towerGroup H n).inv_mem hg,rfl⟩
  obtain ⟨E,ev,rep⟩ := corner_equiv_eval P S T eqT
  refine ⟨T,inferInstance,inferInstance,E,ev,?_⟩
  unfold HasPeriodicScale
  simp only [cornerIntegral,eq] at span ⊢
  exact tower_period (A := ↥T) (W := CornerEnd P) (p := p) (operator_radius p (CornerEnd P)) a ca (corner_shrink H P proj comm fixes)
    (operatorBracket p (CornerEnd P)) (fun _ _ => rfl) ref S E rep span
end Q473Plus.Exact
