import Q473Plus.Lie.RepPack
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix
variable {r d p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

theorem lattice_lift (mb : SectionTheorem) (rank : r ≤ d^2)
    (b : Module.Basis (Fin r) ℤ_[p] M)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (ρ : M →ₗ[ℤ_[p]] Mat d p)
    (rep : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin d → ℤ_[p]) {n : ℕ} (hn : 0 < n)
    (deep : ∀ j, ∀ y ∈ layer A ⊤ (d^2), (p : ℤ_[p])^(repBound mb d*n) ∣ (ρ y *ᵥ v) j) :
    ∃ (B : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (σ : M →ₗ[ℤ_[p]] Mat d p) (w : Fin d → ℤ_[p]),
      (∀ i, ∃ Z : Mat d p, σ (b i) - ρ (b i) = (p : ℤ_[p])^n • Z) ∧
      (∀ i, (p : ℤ_[p])^n ∣ v i - w i) ∧
      (∀ x y, σ (B x y) = σ x * σ y - σ y * σ x) ∧
      ∀ y ∈ layer B ⊤ (d^2), σ y *ᵥ w = 0 := by
  obtain ⟨z,close,near,comm,van⟩ := rep_lift mb rank (packRep b A ρ v) (by
    intro x y
    simp only [pack_linear,pack_bracket,rep]) hn (by
      intro j y hy
      rw [pack_linear]
      exact deep j _ (maps_layer _ A b.equivFun.symm.toLinearMap
        (pack_bracket b A ρ v) (d^2) hy))
  let C := op (evRep z) repB
  let e := b.equivFun
  let B : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M :=
    LinearMap.mk₂ ℤ_[p] (fun x y => e.symm (C (e x) (e y)))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let σ := (repLin (matrices z)).comp e.toLinearMap
  have bc (x y : M) : e (B x y) = C (e x) (e y) := e.apply_symm_apply _
  refine ⟨B,σ,vectorAt z,?_,near,?_,?_⟩
  · intro i
    have ei : e (b i) = Pi.single i 1 := by
      funext k
      simp [e,Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
    change ∃ Z : Mat d p, repLin (matrices z) (e (b i)) - ρ (b i) = _
    rw [ei,repLin_single]
    exact close i
  · intro x y
    simp only [σ,LinearMap.comp_apply,LinearEquiv.coe_coe,bc]
    exact comm _ _
  · intro y hy
    exact van _ (maps_layer B C e.toLinearMap bc (d^2) hy)
end Q473Plus.Lie.Grid.Model
