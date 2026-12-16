import Q473Plus.Lie.RepLift
import Q473Plus.Lie.BasisGrowth
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix
variable {r d p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    (b : Module.Basis (Fin r) ℤ_[p] M)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (ρ : M →ₗ[ℤ_[p]] Mat d p)
    (v : Fin d → ℤ_[p])

noncomputable def packRep : RepVar r d → ℤ_[p]
  | .inl (k,i,j) => b.equivFun (A (b i) (b j)) k
  | .inr (.inl (i,a,c)) => ρ (b i) a c
  | .inr (.inr a) => v a

theorem pack_matrix (i : Fin r) : matrices (packRep b A ρ v) i = ρ (b i) := rfl

theorem pack_linear (x : Fin r → ℤ_[p]) :
    repLin (matrices (packRep b A ρ v)) x = ρ (b.equivFun.symm x) := by
  induction x using coordinates with
  | zero => simp
  | add a c ha hc => simp only [map_add,ha,hc]
  | smul a c hc => simp only [map_smul,hc]
  | base i => rw [repLin_single,pack_matrix,Module.Basis.equivFun_symm_apply]
              simp [Pi.single_apply]

theorem pack_bracket (x y : Fin r → ℤ_[p]) :
    b.equivFun.symm (op (evRep (packRep b A ρ v)) repB x y) =
      A (b.equivFun.symm x) (b.equivFun.symm y) := by
  induction x using coordinates with
  | zero => simp
  | add a c ha hc => simp only [map_add,LinearMap.add_apply,ha,hc]
  | smul a c hc => simp only [map_smul,LinearMap.smul_apply,hc]
  | base i =>
    induction y using coordinates with
    | zero => simp
    | add a c ha hc => simp only [map_add,ha,hc]
    | smul a c hc => simp only [map_smul,hc]
    | base j =>
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext k
      rw [op_single]
      change b.equivFun (A (b i) (b j)) k = _
      simp [Module.Basis.equivFun_symm_apply,Pi.single_apply]

end Q473Plus.Lie.Grid.Model
