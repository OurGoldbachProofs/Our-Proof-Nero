import Q473Plus.Exact.CornerPeriod
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A V R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype R] [DecidableEq R]
    (E : A ≃ₗ[ℚ_[p]] V) (b : Basis R ℚ_[p] V)
local notation "Idx" => SimpleIndex ℚ_[p] A
noncomputable def rationalScale (d : Idx → ℤ) : Module.End ℚ_[p] V :=
  E.toLinearMap.comp ((atomScale (fun i => (p : ℚ_[p]) ^ d i)).comp E.symm.toLinearMap)

theorem rational_bijective (d : Idx → ℤ) : Function.Bijective (rationalScale E d) := by
  have inv (a : Idx → ℤ) (x : V) : rationalScale E (-a) (rationalScale E a x) = x := by
    change depthScale E (-a) (depthScale E a x) = x
    rw [depth_comp, neg_add_cancel]
    simpa [depthScale, Pi.one_def] using scale_one E x
  exact ⟨Function.LeftInverse.injective (inv d),fun x => ⟨rationalScale E (-d) x,
    by simpa using inv (-d) x⟩⟩

theorem unscale_span {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]
    [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
    (f : V →ₗ[ℚ_[p]] W) (inj : Function.Injective f) (X : Set W)
    (full : Submodule.span ℚ_[p] X = LinearMap.range f)
    (d : Idx → ℤ) (F : Submodule ℤ_[p] V)
    (eq : Submodule.span ℤ_[p] X = (F.map (depthScale E d)).map (f.restrictScalars ℤ_[p])) :
    Submodule.span ℚ_[p] (F : Set V) = ⊤ := by
  let g := f.comp (rationalScale E d)
  have ig : Function.Injective g := inj.comp (rational_bijective E d).1
  have rg : Submodule.span ℚ_[p] X = LinearMap.range g := by
    rw [full, show g = f.comp (rationalScale E d) from rfl, LinearMap.range_comp, LinearMap.range_eq_top.mpr
      (rational_bijective E d).2, Submodule.map_top]
  have h := (restrict_span g ig X rg).2
  rw [eq, ← Submodule.map_comp] at h
  change Submodule.span ℚ_[p] (((F.map (g.restrictScalars ℤ_[p])).comap
    (g.restrictScalars ℤ_[p])) : Set V) = ⊤ at h
  rwa [Submodule.comap_map_eq_of_injective (show Function.Injective (g.restrictScalars ℤ_[p]) from ig)] at h
end Q473Plus.Exact
