import Q484.Curve.KummerRank
import Q484.Curve.KummerNatural
import Q484.Curve.PointNorms
import Q484.Curve.PointNormCompatibility
import Q484.Curve.RationalSquare
import Q484.Curve.UnitSupport

namespace Q484.Curve
open Module
noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]

local notation "K" => DescentField
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve F)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

private def pairSpan {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    (ZMod 2 × ZMod 2) →ₗ[ZMod 2] V :=
  (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).smulRight x +
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).smulRight y

private theorem rationalNorm (ι : K →+* F) (σ : F →+* F) (hd : finrank ℚ_[2] F = 5)
    (S : Submodule (ZMod 2) (UnitClasses K))
    (h₁ : (unitProjection K (-1)).toAdd ∈ S)
    (h₂ : (unitProjection K (Units.mk0 2 (by norm_num))).toAdd ∈ S) :
    Function.Injective (((normFive (unitClassMap σ)).comp (unitClassMap ι)).comp
      (S.subtype.comp (pairSpan (⟨_,h₁⟩ : S) (⟨_,h₂⟩ : S)))) := by
  let a := (unitProjection F (-1)).toAdd
  let b := (unitProjection F (Units.mk0 2 (by norm_num))).toAdd
  have hn : unitClassMap ι (unitProjection K (-1)).toAdd = a := by
    rw [unitClassMap_mk, show Units.map ι.toMonoidHom (-1) = -1 by
      apply Units.ext
      change ι (-1) = -1
      simp]
  have ht : unitClassMap ι (unitProjection K (Units.mk0 2 (by norm_num))).toAdd = b := by
    rw [unitClassMap_mk, show Units.map ι.toMonoidHom (Units.mk0 2 (by norm_num)) =
      Units.mk0 2 (by norm_num) by
      apply Units.ext
      change ι 2 = 2
      rw [map_ofNat]]
  have sn : unitClassMap σ a = a := by
    unfold a
    rw [unitClassMap_mk, show Units.map σ.toMonoidHom (-1) = -1 by
      apply Units.ext
      change σ (-1) = -1
      simp]
  have st : unitClassMap σ b = b := by
    unfold b
    rw [unitClassMap_mk, show Units.map σ.toMonoidHom (Units.mk0 2 (by norm_num)) =
      Units.mk0 2 (by norm_num) by
      apply Units.ext
      change σ 2 = 2
      rw [map_ofNat]]
  have fixed (w : UnitClasses F) (e : unitClassMap σ w = w) :
      normFive (unitClassMap σ) w = w := by
    have hw : w+w = 0 := by
      have hn := unitClasses_expTwo (Multiplicative.ofAdd w)
      rw [sq] at hn
      exact hn
    simp only [normFive, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, e,
      hw, zero_add]
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨x,y⟩ h
  have hz := LinearMap.mem_ker.mp h
  change normFive (unitClassMap σ) (unitClassMap ι
    (x • (unitProjection K (-1)).toAdd + y •
      (unitProjection K (Units.mk0 2 (by norm_num))).toAdd)) = 0 at hz
  rw [map_add, map_smul, map_smul, hn, ht, map_add, map_smul, map_smul,
    fixed a sn, fixed b st] at hz
  exact Prod.ext (quinticSquareIndependent F hd x y hz).1
    (quinticSquareIndependent F hd x y hz).2

variable [DecidableEq DescentField] [DecidableEq F]

def concretePair : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ModTwo G :=
  pairSpan (QuotientAddGroup.mk ellipticFirst) (QuotientAddGroup.mk ellipticSecond)

theorem concretePair_first :
    (kummerFirstModTwo K).comp concretePair = pointFirstSpan descentTheta descentThetaRelation := by
  apply LinearMap.ext
  rintro ⟨a,b⟩
  change kummerFirstModTwo K (a • QuotientAddGroup.mk ellipticFirst +
    b • QuotientAddGroup.mk ellipticSecond) = _
  rw [map_add, map_smul, map_smul, kummerFirstModTwo_mk, kummerFirstModTwo_mk,
    ellipticFirst, ellipticSecond, kummerFirst_open, kummerFirst_open]
  rfl

theorem concretePair_norm (x : ZMod 2 × ZMod 2) :
    classNorm (kummerFirstModTwo K (concretePair x)) = 0 ∧
    classNorm (kummerSecondModTwo K (concretePair x)) = 0 := by
  have p := ellipticPointNorms ellipticFirst (Or.inl rfl)
  have q := ellipticPointNorms ellipticSecond (Or.inr rfl)
  simp only [concretePair, pairSpan, LinearMap.add_apply, LinearMap.smulRight_apply,
    map_add, map_smul, kummerFirstModTwo_mk, kummerSecondModTwo_mk,
    p.1,p.2,q.1,q.2, smul_zero, add_zero, and_self]



private def positiveIndex {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (g : X →+ Y) : Prop := g.range.index ≠ 0

theorem concreteRankFromSupport [DecidableEq ℚ_[2]]
    (ι : K →+* F) (σ : F →+* F)
    (distinct : Function.Injective (fun i : Fin 5 => σ^[i.val] (ι descentTheta)))
    (hd : finrank ℚ_[2] F = 5)
    {O R k : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Algebra O F] [IsFractionRing O F] [CommRing R] [Field k] [Fintype k]
    (q : O →+* R) (ρ : R →+* k) (card : Fintype.card k = 32)
    (surj : Function.Surjective q)
    (four : ∀ x, q x = 0 ↔ (4 : O) ∣ x)
    (two : ∀ x, ρ (q x) = 0 ↔ (2 : O) ∣ x)
    (nz : (2 : O) ≠ 0) (t : O) (ht : t^5 = t^3 + 1)
    (e : ι descentTheta = algebraMap O F t)
    (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    (lt : L →+ C) (li : C →+ L) (ldeg : ∀ x, lt (li x) = 5 • x)
    (base : B →+ C) (comm : ∀ x, lt (descentPointMap ι x) = base (tr x))
    (res : ∀ x, descentPointMap ι (incl x) = li (base x))
    {r s : ℕ}
    (g : (Fin r → ℤ) →+ G) (ig : Function.Injective g)
    (fg : positiveIndex (X := Fin r → ℤ) (Y := G) g)
    (b₀ : (Fin s → ℤ) →+ B) (ib : Function.Injective b₀) (fb : b₀.range.index ≠ 0)
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l) (fl : l.range.index ≠ 0)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c) (fc : c.range.index ≠ 0)
    (inv : ∀ x, lt (descentPointMap σ x) = lt x)
    (sum : ∀ y, let a := descentPointMap σ
                y + a y + a (a y) + a (a (a y)) + a (a (a (a y))) = li (lt y)) : r = s + 2 := by
  refine kummerRankDifference tr incl deg lt li ldeg (descentPointMap ι) base comm res
    g ig fg b₀ ib fb l il fl c ic fc (descentPointMap σ) inv sum
    (unitClassMap ι) (unitClassMap σ)
    (kummerFirst_natural ι) (kummerSecond_natural ι)
    (kummerFirst_natural σ) (kummerSecond_natural σ)
    unitSupport unitSupportBound _ (rationalNorm ι σ hd unitSupport unitSupportNegOne unitSupportTwo)
    kummerFirst_mem_unitSupport kummerSecond_mem_unitSupport concretePair ?_ ?_ ?_
  · intro x
    rw [classNormFive ι σ distinct, (concretePair_norm x).1, map_zero]
  · intro x
    rw [classNormFive ι σ distinct, (concretePair_norm x).2, map_zero]
  · rw [concretePair_first]
    exact localPointFirstSpan ι q ρ card surj four two nz t ht e

end
end Q484.Curve

