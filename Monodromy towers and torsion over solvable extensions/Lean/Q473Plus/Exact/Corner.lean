import Q473Plus.Exact.TowerFactor
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    (P : Module.End ℚ_[p] V) (proj : ∀ x, P (P x) = P x)

abbrev CornerEnd := (LinearMap.range P) →L[ℚ_[p]] (LinearMap.range P)

theorem corner_fix (x : LinearMap.range P) (h : ∀ x, P (P x) = P x) : P x.val = x.val := by
  obtain ⟨x,hx⟩ := x.property
  rw [← hx,h]

noncomputable def cornerMap (h : ∀ x, P (P x) = P x) :
    CornerEnd P →ₙ+* Module.End ℤ_[p] V where
  toFun a := ((LinearMap.range P).subtype.comp
    (a.toLinearMap.comp P.rangeRestrict)).restrictScalars ℤ_[p]
  map_zero' := by ext; rfl
  map_add' := by intros; ext; rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    change (a (b (P.rangeRestrict x))).val =
      (a (P.rangeRestrict (b (P.rangeRestrict x)).val)).val
    rw [show P.rangeRestrict (b (P.rangeRestrict x)).val = b (P.rangeRestrict x) from
      Subtype.ext (corner_fix P _ h)]

theorem corner_continuous (h : ∀ x, P (P x) = P x) :
    Continuous fun z : CornerEnd P × V => cornerMap P h z.1 z.2 := by
  have c : Continuous fun z : CornerEnd P × V => P.rangeRestrict z.2 :=
    P.rangeRestrict.continuous_of_finiteDimensional.comp continuous_snd
  exact continuous_subtype_val.comp (continuous_fst.clm_apply c)
end Q473Plus.Exact
