import Q473Plus.Exact.ExactTower
import Q473Plus.Exact.TateReduction
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance] cornerModule
noncomputable def cornerIntegral (n : ℕ) :=
  Submodule.span ℤ_[p] ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n)

theorem lattice_nonarch {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A] [ContinuousSMul ℤ_[p] A]
    [FiniteDimensional ℚ_[p] A] (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (br : ∀ x y, B x y = x*y-y*x) : NonarchimedeanAddGroup A := by
  obtain ⟨L,fg,op⟩ := standardLattice (p := p) (A := A)

  refine { is_nonarchimedean := ?_ }
  intro U hU
  have cb : Continuous fun z : A × A => B z.1 z.2 := by
    simp only [br]
    exact (continuous_fst.mul continuous_snd).sub (continuous_snd.mul continuous_fst)
  obtain ⟨M,_,hm,sub,_⟩ := deepLattice (B) cb L fg op U hU
  have om : IsOpen (M : Set (A)) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have ct : Filter.Tendsto (fun y => y - x) (𝓝 x) (𝓝 (0 : A)) := by
      have c : Continuous fun y : A => y - x := by fun_prop
      simpa only [sub_self] using c.tendsto x
    filter_upwards [ct.eventually hm] with y hy
    exact (M.sub_mem_iff_left hx).mp hy
  exact ⟨⟨M.toAddSubgroup,om⟩,sub⟩

theorem corner_step [CompactSpace H] (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x)
    (ref : FreeLieReferences p) :
    ∀ᶠ n in atTop, cornerIntegral H P (n+1) =
      bracketSpan (operatorBracket p (CornerEnd P)) (cornerIntegral H P n) := by
  letI : IsScalarTower ℤ_[p] ℚ_[p] (CornerEnd P) := by
    constructor
    intro c a x
    change ((c : ℚ_[p]) * a) • x = (c : ℚ_[p]) • a • x
    rw [mul_smul]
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
  have eq (n : ℕ) : cornerIntegral H P n = Submodule.span ℤ_[p]
      ((matrixLog (operator_radius p (CornerEnd P)) ∘ a) '' (towerGroup H n : Set H)) := by
    apply congrArg (Submodule.span ℤ_[p])
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      refine ⟨g⁻¹,(towerGroup H n).inv_mem hg,?_⟩
      change matrixLog _ (cornerAction H P (g⁻¹)⁻¹) = _
      rw [inv_inv];rfl
    · rintro ⟨g,hg,rfl⟩
      exact ⟨g⁻¹,(towerGroup H n).inv_mem hg,rfl⟩
  filter_upwards [exact_tower (operator_radius p (CornerEnd P)) a ca
    (corner_shrink H P proj comm fixes) (operatorBracket p (CornerEnd P)) (fun _ _ => rfl) ref]
    with n hn
  rw [eq,eq]
  exact hn
end Q473Plus.Exact
