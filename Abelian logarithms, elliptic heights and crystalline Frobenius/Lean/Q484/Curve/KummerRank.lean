import Q484.Curve.TraceConclusion
import Q484.Curve.KummerHalf

namespace Q484.Curve
open Module WeierstrassCurve.Affine

noncomputable section

variable {K F : Type*} [Field K] [CharZero K] [DecidableEq K]
  [Field F] [CharZero F] [DecidableEq F]
  [DecidableEq ℚ_[2]]

local notation "G" => WeierstrassCurve.Affine.Point (descentCurve K)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve F)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])


/-- Summation over the five conjugates on local square classes. -/
def normFive (act : UnitClasses F →ₗ[ZMod 2] UnitClasses F) :=
  LinearMap.id + act + act.comp act + act.comp (act.comp act) +
    act.comp (act.comp (act.comp act))

omit [CharZero F] in
private theorem normCoordinate (lt : L →+ C) (li : C →+ L) (σ : L →+ L)
    (sum : ∀ y, y + σ y + σ (σ y) + σ (σ (σ y)) + σ (σ (σ (σ y))) = li (lt y))
    (act : UnitClasses F →ₗ[ZMod 2] UnitClasses F)
    (u : ModTwo L →ₗ[ZMod 2] UnitClasses F)
    (eqv : ∀ y, u (onModTwo σ y) = act (u y)) (y : ModTwo L) :
    normFive act (u y) = u (onModTwo li (onModTwo lt y)) := by
  let s := onModTwo σ
  have h : y + s y + s (s y) + s (s (s y)) + s (s (s (s y))) =
      onModTwo li (onModTwo lt y) := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg (fun w : L => (QuotientAddGroup.mk w : ModTwo L)) (sum z)
  rw [← h]
  simp only [s, normFive, map_add, eqv, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply]

theorem kummerRankDifference
    (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    (lt : L →+ C) (li : C →+ L) (ldeg : ∀ x, lt (li x) = 5 • x)
    (loc : G →+ L) (base : B →+ C) (comm : ∀ x, lt (loc x) = base (tr x))
    (res : ∀ x, loc (incl x) = li (base x))
    {r s : ℕ}
    (g : (Fin r → ℤ) →+ G) (ig : Function.Injective g) (fg : g.range.index ≠ 0)
    (b₀ : (Fin s → ℤ) →+ B) (ib : Function.Injective b₀) (fb : b₀.range.index ≠ 0)
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l) (fl : l.range.index ≠ 0)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c) (fc : c.range.index ≠ 0)
    (σ : L →+ L) (inv : ∀ x, lt (σ x) = lt x)
    (sum : ∀ y, y + σ y + σ (σ y) + σ (σ (σ y)) + σ (σ (σ (σ y))) = li (lt y))

    (j : UnitClasses K →ₗ[ZMod 2] UnitClasses F)
    (act : UnitClasses F →ₗ[ZMod 2] UnitClasses F)
    (hu : ∀ x, kummerFirstModTwo F (onModTwo loc x) = j (kummerFirstModTwo K x))
    (hv : ∀ x, kummerSecondModTwo F (onModTwo loc x) = j (kummerSecondModTwo K x))
    (eu : ∀ x, kummerFirstModTwo F (onModTwo σ x) = act (kummerFirstModTwo F x))
    (ev : ∀ x, kummerSecondModTwo F (onModTwo σ x) = act (kummerSecondModTwo F x))
    (S : Submodule (ZMod 2) (UnitClasses K)) [FiniteDimensional (ZMod 2) S]
    (total : finrank (ZMod 2) S ≤ 4)
    (rational : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] S)
    (indNorm : Function.Injective (((normFive act).comp j).comp (S.subtype.comp rational)))
    (su : ∀ x, kummerFirstModTwo K x ∈ S)
    (sv : ∀ x, kummerSecondModTwo K x ∈ S)
    (pts : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ModTwo G)
    (nu : ∀ x, normFive act (j (kummerFirstModTwo K (pts x))) = 0)
    (nv : ∀ x, normFive act (j (kummerSecondModTwo K (pts x))) = 0)
    (ind : Function.Injective (j.comp ((kummerFirstModTwo K).comp pts))) :
    r = s + 2 := by
  let norm := ((normFive act).comp j).comp S.subtype
  have hr : 2 ≤ finrank (ZMod 2) (LinearMap.range norm) := by
    have inj : Function.Injective (norm.rangeRestrict.comp rational) := by
      intro x y h
      exact indNorm (congrArg Subtype.val h)
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj
  have h₁ := normCoordinate lt li σ sum act (kummerFirstModTwo F) eu
  have h₂ := normCoordinate lt li σ sum act (kummerSecondModTwo F) ev
  have vanish : ∀ x, onModTwo lt (onModTwo loc (pts x)) = 0 := by
    intro x
    have h : onModTwo li (onModTwo lt (onModTwo loc (pts x))) = 0 := by
      apply kummerJointInjective F
      rw [map_zero]
      apply Prod.ext
      · change kummerFirstModTwo F _ = 0
        rw [← h₁, hu, nu]
      · change kummerSecondModTwo F _ = 0
        rw [← h₂, hv, nv]
    rw [← splitFive lt li ldeg (onModTwo lt (onModTwo loc (pts x))), h, map_zero]
  have zeroTr (x : LinearMap.ker (onModTwo tr)) : onModTwo lt (onModTwo loc x.val) = 0 := by
    rw [onModTwo_square loc lt tr base comm, show onModTwo tr x.val = 0 from x.property,
      map_zero]
  let a := (((kummerFirstModTwo K).codRestrict S su).comp
    (LinearMap.ker (onModTwo tr)).subtype).codRestrict (LinearMap.ker norm) (by
      intro x
      change normFive act (j (kummerFirstModTwo K x.val)) = 0
      rw [← hu, h₁, zeroTr, map_zero, map_zero])
  let b := (((kummerSecondModTwo K).codRestrict S sv).comp
    (LinearMap.ker (onModTwo tr)).subtype).codRestrict (LinearMap.ker norm) (by
      intro x
      change normFive act (j (kummerSecondModTwo K x.val)) = 0
      rw [← hv, h₂, zeroTr, map_zero, map_zero])
  have pair : Function.Injective (a.prod b) := by
    intro x y h
    apply Subtype.ext
    apply kummerJointInjective K
    exact Prod.ext (congrArg (fun z => (z.1.val.val : UnitClasses K)) h)
      (congrArg (fun z => (z.2.val.val : UnitClasses K)) h)
  refine ellipticRankDifference tr incl deg lt li ldeg loc base comm res g ig fg b₀ ib fb
    l il fl c ic fc σ inv sum pts (by simp [Module.finrank_prod]) vanish norm total hr
    a b pair (j.comp (S.subtype.comp (LinearMap.ker norm).subtype))
    (kummerFirstModTwo F) (kummerSecondModTwo F) (fun x => hu x.val) (fun x => hv x.val)
    ?_ act eu
  intro x y h
  apply ind
  simpa only [LinearMap.comp_apply, hu] using h

end
end Q484.Curve

