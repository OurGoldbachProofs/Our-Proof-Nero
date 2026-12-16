import Q473Plus.Cad.KernelAction
import Q473Plus.Cad.NormalizedPower
open Set Filter Topology NormedSpace
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]

theorem loop_witness (ρ : G →* Aˣ) (γ : G) (H : Subgroup G)
    (hst : ∀ g : G, ∀ Y ∈ tangentCore ℚ_[p] ρ H, adjointMatrix ρ g Y ∈ tangentCore ℚ_[p] ρ H)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤)
    (proper : ¬ curveSpace ℚ_[p] ρ ⊤ ≤ curveSpace ℚ_[p] ρ H)
    (act : L ≃ₗ⁅ℚ⁆ L) (ha : ∀ x, f (act x) = adjointMatrix ρ γ (f x))
    (a : ℕ) (move : ∃ x : L, adjointMatrix ρ (γ ^ a) (f x) - f x ∉ tangentCore ℚ_[p] ρ H) :
    ∃ D : LieIdeal ℚ L, (∀ x, x ∈ D ↔ f x ∈ tangentCore ℚ_[p] ρ H) ∧
      ∃ P : Equiv.Perm (retainedSum D), (∀ x, (P x).val = act x.val) ∧ P ^ a ≠ 1 := by
  obtain ⟨D,hd,_⟩ := rational_kernel_exists ρ H f hbr span proper
  obtain ⟨P,hP⟩ := induced_permutation ρ H f D hd γ act ha (hst γ) (hst γ⁻¹)
  refine ⟨D,hd,P,hP,?_⟩
  intro he
  have pow (m : ℕ) (x : L) : f (act^[m] x) = adjointMatrix ρ (γ ^ m) (f x) := by
    induction m with
    | zero => simp [adjointMatrix]
    | succ m ih =>
      rw [Function.iterate_succ_apply',ha,ih,pow_succ']
      simp [adjointMatrix,mul_assoc]
  have fix (m : ℕ) (x : retainedSum D) : ((P ^ m) x).val = act^[m] x.val := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply,hP,ih,Function.iterate_succ_apply']
  obtain ⟨x,hx⟩ := move
  apply hx
  rw [← pow,← map_sub,← hd]
  have top := retained_sup D
  have mem : x ∈ D ⊔ retainedSum D := by rw [sup_comm,top]; exact LieSubmodule.mem_top _
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (show x ∈ D.toSubmodule ⊔ (retainedSum D).toSubmodule from mem)
  have stable (m : ℕ) : act^[m] y ∈ D := by
    induction m with
    | zero => exact hy
    | succ m ih => rw [Function.iterate_succ_apply',hd,ha]; exact hst γ _ ((hd _).mp ih)
  have add (m : ℕ) : act^[m] (y + z) = act^[m] y + act^[m] z := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih,map_add]
  have eq : act^[a] z = z := by simpa [he] using (fix a ⟨z,hz⟩).symm
  rw [add,eq,add_sub_add_right_eq_sub]
  exact D.sub_mem (stable a) hy
end Q473Plus.Cad
