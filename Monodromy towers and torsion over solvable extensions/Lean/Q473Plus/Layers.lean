import Q473.Main.Claims
import Q473Plus.Representatives

noncomputable section
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

abbrev SolTorsion := ↥(torsionOver A (solvableClosure K))

def layers (h : ℕ) : AddSubgroup (SolTorsion A) :=
  (torsionOver A (solvableLayer K h)).comap (torsionOver A (solvableClosure K)).subtype

theorem layers_mono : Monotone (layers A) := by
  intro i j hij x hx
  exact ⟨fun σ hσ => hx.1 σ
    (IntermediateField.fixingSubgroup_le (solvableLayer_mono K hij) hσ), hx.2⟩

theorem exhausts (x : SolTorsion A) : ∃ h, x ∈ layers A h := by
  obtain ⟨h, hh⟩ := exists_level_fixing_of_open K
    (A.point_stabilizer_isOpen x.val) x.property.1
  exact ⟨h, hh, x.property.2⟩

def layerEquiv (h : ℕ) : ↥(layers A h) ≃+ ↥(torsionOver A (solvableLayer K h)) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, fun σ hσ => y.property.1 σ
    (IntermediateField.fixingSubgroup_le (solvableLayer_le_solvableClosure K h) hσ),
    y.property.2⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end Q473Plus
