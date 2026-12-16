import Q484.Curve.ResidueOrder
import Q484.Curve.KummerNatural
import Q484.Curve.EllipticAction

namespace Q484.Curve
noncomputable section
open scoped Classical

def complexFive : Fin 5 ≃ (DescentField →ₐ[ℚ] ℂ) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card, descentFieldDegree])

def complexFiveMap (j : Fin 5) : DescentField →+* ℂ := (complexFive j).toRingHom

theorem complexFiveMap_injective : Function.Injective complexFiveMap := by
  intro i j h
  apply complexFive.injective
  exact AlgHom.ext fun x => DFunLike.congr_fun h x

private def conjEmbedding (f : DescentField →ₐ[ℚ] ℂ) : DescentField →ₐ[ℚ] ℂ :=
  ((starRingAut : ℂ ≃+* ℂ).toRingHom.comp f.toRingHom).toRatAlgHom

private theorem conjEmbedding_twice (f : DescentField →ₐ[ℚ] ℂ) :
    conjEmbedding (conjEmbedding f) = f := by
  apply AlgHom.ext
  intro x
  exact star_star (f x)

def complexPerm : Equiv.Perm (Fin 5) :=
  complexFive.trans ((show Equiv.Perm (DescentField →ₐ[ℚ] ℂ) from
    ⟨conjEmbedding, conjEmbedding, conjEmbedding_twice, conjEmbedding_twice⟩).trans
    complexFive.symm)

theorem complexFiveConj (j : Fin 5) :
    (starRingAut : ℂ ≃+* ℂ).toRingHom.comp (complexFiveMap (complexPerm j)) = complexFiveMap j := by
  change (conjEmbedding (complexFive (complexFive.symm (conjEmbedding (complexFive j))))).toRingHom =
    (complexFive j).toRingHom
  rw [complexFive.apply_symm_apply, conjEmbedding_twice]

theorem complexFivePointConj [DecidableEq DescentField] [DecidableEq ℂ]
    (j : Fin 5) (P : (descentCurve DescentField).Point) :
    ellipticConj (starRingAut : ℂ ≃+* ℂ) (descentPointMap (complexFiveMap (complexPerm j)) P) =
      descentPointMap (complexFiveMap j) P := by
  have h : ∀ Q : (descentCurve ℂ).Point, ellipticConj (starRingAut : ℂ ≃+* ℂ) Q =
      descentPointMap (starRingAut : ℂ ≃+* ℂ).toRingHom Q := by
    intro Q
    cases Q <;> rfl
  rw [h, descentPointMap_comp, complexFiveConj]

theorem complexTrace_strict [DecidableEq DescentField] [DecidableEq ℂ]
    {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    (Γ : AddSubgroup (geometricTrace (descentCurve ℂ).Point))
    (diagonal : ∀ x ∈ Γ, ∃ P : (descentCurve DescentField).Point,
      ∀ j, x.val j = descentPointMap (complexFiveMap j) P)
    (T : geometricTrace (descentCurve ℂ).Point) (hT : T ∈ Γ)
    (infinite : ∀ b : ℕ, 0 < b → b • T ≠ 0)
    (L : (descentCurve ℂ).Point →+ V) (a : F)
    (scalar : ∀ x, L (ellipticCM Complex.I Complex.I_sq x) = a • L x) :
    divisionSet Γ ⊂ logPreimage Γ (traceLog L) F := by
  refine ellipticTrace_strict Γ Complex.I Complex.I_sq (starRingAut : ℂ ≃+* ℂ) Complex.conj_I
    complexPerm ?_ T hT infinite L a scalar
  intro x hx j
  obtain ⟨P, hp⟩ := diagonal x hx
  rw [hp, hp, complexFivePointConj]

end
end Q484.Curve

