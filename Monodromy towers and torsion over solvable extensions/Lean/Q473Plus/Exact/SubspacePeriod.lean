import Q473Plus.Exact.RestrictedPeriod
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A W : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedRing W] [NormedAlgebra ℚ_[p] W] [Module ℤ_[p] W]
    [IsScalarTower ℤ_[p] ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    [ContinuousSMul ℤ_[p] W] [IsUltrametricDist W]
local notation "Idx" => SimpleIndex ℚ_[p] A

theorem subspace_period (S : Submodule ℚ_[p] W)
    (E : A ≃ₗ[ℚ_[p]] S) (C : W →ₗ[ℤ_[p]] W →ₗ[ℤ_[p]] W)
    (br : ∀ x y, C (E x).val (E y).val = (E ⁅x,y⁆).val)
    (cb : Continuous fun z : W × W => C z.1 z.2)
    (X : ℕ → Set W) (small : ∀ U ∈ 𝓝 (0 : W), ∀ᶠ n in atTop, X n ⊆ U)
    (span : ∀ᶠ n in atTop, Submodule.span ℚ_[p] (X n) = S)
    (stable : ∀ᶠ j in atTop, ∀ n ≥ j, ∀ x ∈ Submodule.span ℤ_[p] (X j),
      ∀ y ∈ Submodule.span ℤ_[p] (X n), C x y ∈ Submodule.span ℤ_[p] (X n))
    (step : ∀ᶠ n in atTop, Submodule.span ℤ_[p] (X (n+1)) =
      bracketSpan C (Submodule.span ℤ_[p] (X n))) :
    ∃ (d : ℕ → Idx → ℤ) (F : ℕ → Submodule ℤ_[p] S),
      Finite (Set.range F) ∧
      (∀ᶠ n in atTop, Submodule.span ℤ_[p] (X n) =
        ((F n).map (depthScale E (d n))).map (S.subtype.restrictScalars ℤ_[p])) ∧
      ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, F (n+q) = F n) ∧
        ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
          ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  have eq (x y : S) : C x.val y.val = (E ⁅E.symm x,E.symm y⁆).val := by
    rw [← br,E.apply_symm_apply,E.apply_symm_apply]
  let B : S →ₗ[ℤ_[p]] S →ₗ[ℤ_[p]] S := LinearMap.mk₂ ℤ_[p]
    (fun x y : S => E ⁅E.symm x,E.symm y⁆)
    (by intros;apply Subtype.ext;rw [Submodule.coe_add,← eq,← eq,← eq,Submodule.coe_add,map_add,LinearMap.add_apply])
    (by intros;apply Subtype.ext;simp only [← eq,Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply])
    (by intros;apply Subtype.ext;rw [Submodule.coe_add,← eq,← eq,← eq,Submodule.coe_add,map_add])
    (by intros;apply Subtype.ext;simp only [← eq,Submodule.coe_smul_of_tower,map_smul])
  have ct : Continuous (fun z : S × S => B z.1 z.2) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun z : S × S => (E ⁅E.symm z.1,E.symm z.2⁆).val)
    simp only [← eq]
    exact cb.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  letI : ContinuousSMul ℤ_[p] S := by
    constructor
    apply continuous_induced_rng.mpr
    change Continuous (fun z : ℤ_[p] × S => z.1 • z.2.val)
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  exact restricted_period E S.subtype IsEmbedding.subtypeVal B C (fun _ _ => rfl) ct eq
    X small (by simpa only [Submodule.range_subtype] using span) stable step
end Q473Plus.Exact
