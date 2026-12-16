import Q473Plus.Exact.AtomScale
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime] {A V : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (E : A ≃ₗ[ℚ_[p]] V)

noncomputable def transportScale (a : SimpleIndex ℚ_[p] A → ℚ_[p]) : Module.End ℤ_[p] V :=
  (E.toLinearMap.comp ((atomScale a).comp E.symm.toLinearMap)).restrictScalars ℤ_[p]

theorem scale_one (x : V) : transportScale E 1 x = x := by
  change E (atomScale 1 (E.symm x)) = x
  simp [atom_scale_apply,atom_sum]

theorem scale_mul (a b : SimpleIndex ℚ_[p] A → ℚ_[p]) (x : V) :
    transportScale E a (transportScale E b x) = transportScale E (a*b) x := by
  change E (atomScale a (E.symm (E (atomScale b (E.symm x))))) = _
  rw [E.symm_apply_apply,atom_scale_mul]
  rfl

theorem scale_stable (Q L : Submodule ℤ_[p] V)
    (stable : ∀ x ∈ Q, ∀ y ∈ L, E ⁅E.symm x,E.symm y⁆ ∈ L)
    (a : SimpleIndex ℚ_[p] A → ℚ_[p]) :
    ∀ x ∈ Q, ∀ y ∈ L.map (transportScale E a),
      E ⁅E.symm x,E.symm y⁆ ∈ L.map (transportScale E a) := by
  rintro x hx _ ⟨y,hy,rfl⟩
  refine ⟨_,stable x hx y hy,?_⟩
  change E (atomScale a (E.symm (E _))) = E ⁅E.symm x,E.symm (E (atomScale a (E.symm y)))⁆
  rw [E.symm_apply_apply,E.symm_apply_apply,atom_scale_ad]
end Q473Plus.Exact
