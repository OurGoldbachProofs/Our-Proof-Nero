import Q484.Curve.StollProductFormula
import Q484.Curve.DVROrders

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry IsDedekindDomain
open scoped WithZero
noncomputable section
set_option maxHeartbeats 1200000

theorem stoll_regular_of_nonneg {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    {p : R} (hp : Irreducible p) (r : Lˣ) (hr : 0 ≤ stollOrd hp r) :
    ∃ y : R, algebraMap R L y = r.val := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R r.val
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hmb : algebraMap R L b ≠ 0 := by
    exact fun h => hb' (IsFractionRing.injective R L (h.trans (map_zero _).symm))
  have heq : algebraMap R L a = r.val * algebraMap R L b := by
    exact (div_eq_iff hmb).mp he
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,map_zero] at heq
    exact mul_ne_zero r.ne_zero hmb heq.symm
  obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hp
  obtain ⟨n,v,hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb' hp
  let w := Units.mk0 _ hmb
  have hm := stollOrd_normalized hp u m (r*w) (by rw [← hu,heq]; rfl)
  have hn := stollOrd_normalized hp v n w (by rw [← hv]; rfl)
  rw [stollOrd_mul,hn] at hm
  have le : n ≤ m := by omega
  have hd : b ∣ a := by
    rw [hu,hv]
    exact mul_dvd_mul (v.isUnit.dvd) (pow_dvd_pow p le)
  obtain ⟨y,hy⟩ := hd
  refine ⟨y,mul_right_cancel₀ hmb ?_⟩
  rw [← heq,hy,map_mul,mul_comm]

variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (D : (fieldSource k ⟶ C) →₀ ℤ) (o : (fieldSource k ⟶ C)) (ho : D o = 0)

include ho in
theorem stollSectionGerm :
    ∃ g : stollSections C π irr D →ₗ[k] stollStalk C o,
      (∀ s, algebraMap (stollStalk C o) F (g s) = s.val) ∧ Function.Injective g := by
  have reg (s : stollSections C π irr D) : ∃ y : stollStalk C o,
      algebraMap (stollStalk C o) F y = s.val := by
    by_cases hz : s.val = 0
    · exact ⟨0, (map_zero _).trans hz.symm⟩
    let r := Units.mk0 _ hz
    have h : (stollPrime (irr o)).valuation F r.val ≤ WithZero.exp (D o) := s.property o
    rw [ho,← WithZero.log_le_iff_le_exp (by simp)] at h
    exact stoll_regular_of_nonneg (irr o) r (neg_nonneg.mpr h)
  choose f hf using reg
  have hi := IsFractionRing.injective (stollStalk C o) F
  let g : stollSections C π irr D →ₗ[k] stollStalk C o :=
    { toFun := f
      map_add' := by
        intro a b
        apply hi
        rw [hf,map_add,hf,hf]
        rfl
      map_smul' := by
        intro c a
        apply hi
        rw [hf,RingHom.id_apply,Algebra.smul_def,map_mul,hf,← IsScalarTower.algebraMap_apply]
        change c • a.val = _
        rw [Algebra.smul_def] }
  refine ⟨g,hf,fun a b h => Subtype.ext ?_⟩
  rw [← hf a,← hf b,show f a = f b from h]

include ho in
theorem stollSectionExpansion (expand : stollStalk C o →ₐ[k] PowerSeries k)
    (param : expand (π o) = PowerSeries.X) :
    ∃ g : stollSections C π irr D →ₗ[k] stollStalk C o,
      (∀ s, algebraMap (stollStalk C o) F (g s) = s.val) ∧ Function.Injective g ∧
      Function.Injective (expand.toLinearMap.comp g) := by
  obtain ⟨g,hg,hi⟩ := stollSectionGerm C π irr D o ho
  exact ⟨g,hg,hi,(dvr_expansion_injective (irr o) expand param).comp hi⟩

end
end Q484.Curve
