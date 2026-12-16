import Q473Plus.Exact.ResidualOpen
import Q473Plus.Exact.ProjectedTower
open Set Module Matrix
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

noncomputable def transposeDual : H →* Module.End ℚ_[p] (N → ℚ_[p]) where
  toFun g := Matrix.toLin' (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (g⁻¹).val.val)ᵀ)
  map_one' := by rw [inv_one,Subgroup.coe_one,Units.val_one,map_one,transpose_one]; ext x; simp
  map_mul' g h := by
    simp only [_root_.mul_inv_rev,Subgroup.coe_mul,Units.val_mul,map_mul,transpose_mul]
    exact Matrix.toLin'_mul _ _

noncomputable def residualGroup : Subgroup H := ⨅ n, (Subgroup.derivedSeries H n).topologicalClosure

instance residualNormal : (residualGroup H).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.is_normal_topologicalClosure _

theorem residual_set : (residualGroup H : Set H) = ⋂ n, closedLevel H n := by
  ext g
  rw [Set.mem_iInter]
  exact Subgroup.mem_iInf

theorem integral_full : Submodule.span ℚ_[p] (Lat : Set (N → ℚ_[p])) = ⊤ := by
  rw [← (Pi.basisFun ℚ_[p] N).span_eq]
  apply le_antisymm (by rw [(Pi.basisFun ℚ_[p] N).span_eq]; exact le_top)
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨Pi.single i 1,?_⟩
  ext j
  rw [Pi.basisFun_apply]
  change algebraMap ℤ_[p] ℚ_[p] ((Pi.single i 1 : N → ℤ_[p]) j) = _
  simp [Pi.single_apply,apply_ite]

theorem transpose_open (P : Module.End ℤ_[p] (N → ℚ_[p]))
    (fixed : ∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x)
    {I : Type} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (W i))
    (cover : ⨆ i, W i = ⊤) :
    IsOpen ((differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) ⊔
      LinearMap.range P : Submodule ℤ_[p] (N → ℚ_[p])) : Set (N → ℚ_[p])) := by
  rw [← residual_set]
  have eq : differencesOn (rationalTranspose H) Lat (residualGroup H) =
      differencesOn (fun g => rationalTranspose H g⁻¹) Lat (residualGroup H) := by
    apply le_antisymm
    · apply (differencesOn_le _ _ _ _).mpr
      intro g hg x hx
      have h := (differencesOn_le (fun g => rationalTranspose H g⁻¹) Lat _ (residualGroup H)).mp
        le_rfl g⁻¹ ((residualGroup H).inv_mem hg) x hx
      simpa only [inv_inv] using h
    · exact (differencesOn_le _ _ _ _).mpr fun g hg x hx =>
        (differencesOn_le (rationalTranspose H) Lat _ (residualGroup H)).mp le_rfl
          g⁻¹ ((residualGroup H).inv_mem hg) x hx
  rw [eq]
  refine residual_open (transposeDual H) (residualGroup H) _ (fun _ _ => rfl) Lat
    integral_full P ?_ W simple cover
  intro x hx
  apply fixed
  rw [← residual_set]
  intro g hg
  have h := hx g⁻¹ ((residualGroup H).inv_mem hg)
  change rationalTranspose H (g⁻¹)⁻¹ x = x at h
  rwa [inv_inv] at h
end Q473Plus.Exact
