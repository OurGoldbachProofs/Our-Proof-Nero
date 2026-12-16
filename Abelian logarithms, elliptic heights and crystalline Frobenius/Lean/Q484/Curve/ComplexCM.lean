import Q484.Rank.CounterModel
import Q484.Spread.UniversalReflect

namespace Q484.Curve
open Q484.Geometry Q484.Rank Q484.Spread CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
variable [DecidableEq Ω] (M : CounterModel)
local notation "X" => ambientBase M.E.variety Ω
local notation "R" => geometricEllipticEnd M.E (M.c.t Ω)
local notation "coord" => (AddEquiv.trans (AddEquiv.symm (extendedPoints M.E)) (M.c.t Ω))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def ComplexCM (emb : Ω →+* ℂ) : Prop :=
  letI := emb.toAlgebra
  ∃ i : X ⟶ X, IsMonHom i ∧
    ∀ g : baseChange ℂ X ⟶ baseChange ℂ X, IsMonHom g →
      ∃ a b : ℤ, Additive.ofMul g =
        a • Additive.ofMul (𝟙 (baseChange ℂ X)) +
        b • Additive.ofMul ((Over.pullback (fieldSpecMap Ω ℂ)).map i)

theorem complexCM_bound (emb : Ω →+* ℂ) (h : ComplexCM M emb) :
    Module.Finite ℤ ↥R ∧ finrank ℤ ↥R ≤ 2 := by
  letI := emb.toAlgebra
  obtain ⟨i, hi, gen⟩ := h
  let φ : schemePoints X X →+ schemePoints (baseChange ℂ X) (baseChange ℂ X) :=
    { toFun := fun x => Additive.ofMul ((Over.pullback (fieldSpecMap Ω ℂ)).map x.toMul)
      map_zero' := congrArg Additive.ofMul (Functor.map_one (Over.pullback (fieldSpecMap Ω ℂ)))
      map_add' := fun x y => congrArg Additive.ofMul
        (Functor.map_mul (Over.pullback (fieldSpecMap Ω ℂ)) x.toMul y.toMul) }
  have inj : Function.Injective φ := by
    intro x y he
    apply Additive.toMul.injective
    apply Model.field_pullback_injective (K := ℂ) X
    exact congrArg Additive.toMul he
  have hid : φ (Additive.ofMul (𝟙 X)) = Additive.ofMul (𝟙 (baseChange ℂ X)) :=
    congrArg Additive.ofMul ((Over.pullback (fieldSpecMap Ω ℂ)).map_id X)
  let I : ↥R := ⟨geometricEllipticAction M.E (M.c.t Ω) i hi,
    geometricEllipticAction_mem M.E (M.c.t Ω) i hi⟩
  let L : ℤ × ℤ →ₗ[ℤ] ↥R :=
    (LinearMap.toSpanSingleton ℤ ↥R 1).coprod (LinearMap.toSpanSingleton ℤ ↥R I)
  have sur : Function.Surjective L := by
    intro f
    obtain ⟨g,hg,hf⟩ := (mem_geometricEllipticEnd M.E (M.c.t Ω) f.val).mp f.property
    obtain ⟨a,b,he⟩ := gen ((Over.pullback (fieldSpecMap Ω ℂ)).map g) (by infer_instance)
    have eq : Additive.ofMul g = a • Additive.ofMul (𝟙 X) + b • Additive.ofMul i := by
      apply inj
      rw [map_add, map_zsmul, map_zsmul, hid]
      exact he
    refine ⟨(a,b), ?_⟩
    change a • (1 : ↥R) + b • I = f
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := (coord).surjective y
    let ev : ↥R →+ WeierstrassCurve.Affine.Point (descentCurve Ω) :=
      { toFun := fun z => z.val (coord x)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (a • (1 : ↥R) + b • I) = f.val (coord x)
    rw [map_add, map_zsmul, map_zsmul, hf]
    have hx := congrArg (restrictPoints X x.toMul) eq
    rw [map_add, map_zsmul, map_zsmul] at hx
    have hx' : Additive.ofMul (x.toMul ≫ g) =
        a • x + b • Additive.ofMul (x.toMul ≫ i) := by
      have hid' : restrictPoints X x.toMul (Additive.ofMul (𝟙 X)) = x :=
        congrArg Additive.ofMul (Category.comp_id x.toMul)
      rw [hid'] at hx
      exact hx
    rw [hx', map_add, map_zsmul, map_zsmul]
    exact congrArg (fun z => a • coord x + b • z)
      (geometricEllipticAction_apply M.E (M.c.t Ω) i hi x)
  refine ⟨Module.Finite.of_surjective L sur, ?_⟩
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_surjective sur

end
end Q484.Curve
