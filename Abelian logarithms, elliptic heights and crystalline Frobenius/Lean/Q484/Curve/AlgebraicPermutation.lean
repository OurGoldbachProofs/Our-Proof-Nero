import Q484.Curve.ResidueOrder
import Q484.Curve.KummerNatural
import Q484.Curve.EllipticAction

namespace Q484.Curve
noncomputable section
open scoped Classical

private abbrev AC := AlgebraicClosure ℚ

private def realization : AC ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
  IsAlgClosure.equiv ℚ _ _

private def restrictedStar (x : algebraicClosure ℚ ℂ) : algebraicClosure ℚ ℂ :=
  ⟨star x.val, (map_mem_algebraicClosure_iff
    (starRingAut : ℂ ≃+* ℂ).toRingHom.toRatAlgHom).mpr x.property⟩

private def restrictedConj : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ where
  toFun := restrictedStar
  invFun := restrictedStar
  left_inv x := Subtype.ext (star_star x.val)
  right_inv x := Subtype.ext (star_star x.val)
  map_add' x y := Subtype.ext (star_add x.val y.val)
  map_mul' x y := Subtype.ext (map_mul (starRingAut : ℂ ≃+* ℂ) x.val y.val)

def algebraicConj : AC ≃+* AC :=
  (realization.toRingEquiv.trans restrictedConj).trans realization.symm.toRingEquiv

theorem algebraicConj_twice (x : AC) : algebraicConj (algebraicConj x) = x := by
  change realization.symm (restrictedConj (realization
    (realization.symm (restrictedConj (realization x))))) = x
  rw [realization.apply_symm_apply]
  have h : restrictedConj (restrictedConj (realization x)) = realization x :=
    Subtype.ext (star_star (realization x).val)
  rw [h, realization.symm_apply_apply]

private def numberI : algebraicClosure ℚ ℂ :=
  ⟨Complex.I, mem_algebraicClosure_iff.mpr (by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h
      have e := congrArg (Polynomial.eval (0 : ℚ)) h
      simp at e
    · simp [Complex.I_sq])⟩

def algebraicI : AC := realization.symm numberI

theorem algebraicI_sq : algebraicI ^ 2 = -1 := by
  have h : numberI ^ 2 = -1 := Subtype.ext Complex.I_sq
  rw [algebraicI, ← map_pow, h, map_neg, map_one]

theorem algebraicConj_I : algebraicConj algebraicI = -algebraicI := by
  change realization.symm (restrictedConj (realization (realization.symm numberI))) =
    -realization.symm numberI
  have h : restrictedConj numberI = -numberI := Subtype.ext Complex.conj_I
  rw [realization.apply_symm_apply, h, map_neg]

def algebraicFive : Fin 5 ≃ (DescentField →ₐ[ℚ] AC) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card, descentFieldDegree])

def algebraicFiveMap (j : Fin 5) : DescentField →+* AC := (algebraicFive j).toRingHom

theorem algebraicFiveMap_injective : Function.Injective algebraicFiveMap := by
  intro i j h
  apply algebraicFive.injective
  exact AlgHom.ext fun x => DFunLike.congr_fun h x

private def algConjEmbedding (f : DescentField →ₐ[ℚ] AC) : DescentField →ₐ[ℚ] AC :=
  (algebraicConj.toRingHom.comp f.toRingHom).toRatAlgHom

private theorem algConjEmbedding_twice (f : DescentField →ₐ[ℚ] AC) :
    algConjEmbedding (algConjEmbedding f) = f := by
  apply AlgHom.ext
  intro x
  exact algebraicConj_twice (f x)

def algebraicPerm : Equiv.Perm (Fin 5) :=
  algebraicFive.trans ((show Equiv.Perm (DescentField →ₐ[ℚ] AC) from
    ⟨algConjEmbedding, algConjEmbedding, algConjEmbedding_twice, algConjEmbedding_twice⟩).trans
    algebraicFive.symm)

theorem algebraicFiveConj (j : Fin 5) :
    algebraicConj.toRingHom.comp (algebraicFiveMap (algebraicPerm j)) = algebraicFiveMap j := by
  change (algConjEmbedding (algebraicFive (algebraicFive.symm (algConjEmbedding (algebraicFive j))))).toRingHom =
    (algebraicFive j).toRingHom
  rw [algebraicFive.apply_symm_apply, algConjEmbedding_twice]

theorem algebraicFivePointConj [DecidableEq DescentField] [DecidableEq AC]
    (j : Fin 5) (P : (descentCurve DescentField).Point) :
    ellipticConj algebraicConj (descentPointMap (algebraicFiveMap (algebraicPerm j)) P) =
      descentPointMap (algebraicFiveMap j) P := by
  have h : ∀ Q : (descentCurve AC).Point, ellipticConj algebraicConj Q =
      descentPointMap algebraicConj.toRingHom Q := by
    intro Q
    cases Q <;> rfl
  rw [h, descentPointMap_comp, algebraicFiveConj]

theorem algebraicTrace_strict [DecidableEq DescentField] [DecidableEq AC]
    {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    (Γ : AddSubgroup (geometricTrace (descentCurve AC).Point))
    (diagonal : ∀ x ∈ Γ, ∃ P : (descentCurve DescentField).Point,
      ∀ j, x.val j = descentPointMap (algebraicFiveMap j) P)
    (T : geometricTrace (descentCurve AC).Point) (hT : T ∈ Γ)
    (infinite : ∀ b : ℕ, 0 < b → b • T ≠ 0)
    (L : (descentCurve AC).Point →+ V) (a : F)
    (scalar : ∀ x, L (ellipticCM algebraicI algebraicI_sq x) = a • L x) :
    divisionSet Γ ⊂ logPreimage Γ (traceLog L) F := by
  refine ellipticTrace_strict Γ algebraicI algebraicI_sq algebraicConj algebraicConj_I
    algebraicPerm ?_ T hT infinite L a scalar
  intro x hx j
  obtain ⟨P, hp⟩ := diagonal x hx
  rw [hp, hp, algebraicFivePointConj]

end
end Q484.Curve


