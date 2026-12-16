import Q484.Curve.UnitDimension
import Q484.Curve.RealPlaces
import Q484.Curve.EvenSquare
import Q484.Curve.KummerValuation

namespace Q484.Curve
noncomputable section

local notation "K" => DescentField
local notation "O" => DescentIntegers

def integralUnitClasses : Additive Oˣ →+ UnitClasses K where
  toFun x := (unitProjection K (Units.map (algebraMap O K).toMonoidHom x.toMul)).toAdd
  map_zero' := by
    change (unitProjection K (Units.map (algebraMap O K).toMonoidHom 1)).toAdd = 0
    rw [map_one, map_one]
    rfl
  map_add' x y := by
    change (unitProjection K (Units.map (algebraMap O K).toMonoidHom
      (x.toMul * y.toMul))).toAdd = _
    rw [map_mul, map_mul]
    rfl

def unitSupport : Submodule (ZMod 2) (UnitClasses K) :=
  Submodule.span (ZMod 2) (Set.range integralUnitClasses) ⊔
    Submodule.span (ZMod 2) {(unitProjection K (Units.mk0 2 (by norm_num))).toAdd}

instance unitSupportFinite : FiniteDimensional (ZMod 2) unitSupport :=
  (unitAndTwoBound descentInfinitePlaces.le integralUnitClasses
    (unitProjection K (Units.mk0 2 (by norm_num))).toAdd).1

theorem unitSupportBound : Module.finrank (ZMod 2) unitSupport ≤ 4 :=
  (unitAndTwoBound descentInfinitePlaces.le integralUnitClasses
    (unitProjection K (Units.mk0 2 (by norm_num))).toAdd).2

theorem unitSupportIntegral (u : Oˣ) :
    (unitProjection K (Units.map (algebraMap O K).toMonoidHom u)).toAdd ∈ unitSupport :=
  (show Submodule.span (ZMod 2) (Set.range integralUnitClasses) ≤ unitSupport from le_sup_left)
    (Submodule.subset_span (Set.mem_range_self (Additive.ofMul u)))

theorem unitSupportNegOne : (unitProjection K (-1)).toAdd ∈ unitSupport := by
  have e : Units.map (algebraMap O K).toMonoidHom (-1) = -1 := by
    apply Units.ext
    change algebraMap O K (-1) = -1
    simp
  simpa only [e] using unitSupportIntegral (-1)

theorem unitSupportTwo :
    (unitProjection K (Units.mk0 2 (by norm_num))).toAdd ∈ unitSupport := by
  unfold unitSupport
  exact (show Submodule.span (ZMod 2) {(unitProjection K (Units.mk0 2 (by norm_num))).toAdd}
    ≤ _ from le_sup_right) (Submodule.subset_span (Set.mem_singleton _))

variable [DecidableEq DescentField]

theorem kummer_mem_unitSupport (P : (descentCurve K).Point) (c : UnitClasses K)
    (hc : c = kummerFirst K P ∨ c = kummerSecond K P) : c ∈ unitSupport := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨u,n,y,hy⟩ := evenSquare (a.toMul : K) a.toMul.ne_zero
    (fun v hv => kummerValuation v hv P a.toMul hc)
  have hn : y ≠ 0 := by
    intro e
    exact a.toMul.ne_zero (by rw [hy, e]; ring)
  have eq : a.toMul = Units.map (algebraMap O K).toMonoidHom u *
      (Units.mk0 2 (by norm_num) : Kˣ)^n * (Units.mk0 y hn)^2 := by
    apply Units.ext
    simpa using hy
  change (unitProjection K a.toMul).toAdd ∈ unitSupport
  rw [eq, map_mul, map_pow, unitClasses_expTwo, mul_one, map_mul, map_pow]
  rw [toAdd_mul, toAdd_pow]
  apply unitSupport.add_mem (unitSupportIntegral u)
  exact unitSupport.toAddSubgroup.nsmul_mem unitSupportTwo n

theorem kummerFirst_mem_unitSupport (x : ModTwo (descentCurve K).Point) :
    kummerFirstModTwo K x ∈ unitSupport := by
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact kummer_mem_unitSupport P _ (Or.inl rfl)

theorem kummerSecond_mem_unitSupport (x : ModTwo (descentCurve K).Point) :
    kummerSecondModTwo K x ∈ unitSupport := by
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact kummer_mem_unitSupport P _ (Or.inr rfl)

end
end Q484.Curve

