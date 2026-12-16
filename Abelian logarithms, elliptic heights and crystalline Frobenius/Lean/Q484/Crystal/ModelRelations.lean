import Q484.Crystal.NormalizedModel
import Q484.Crystal.ModelEvaluation

namespace Q484.Crystal
open Polynomial

/-- All relations over the parameter ring persist simultaneously.
One can include inverses among the coordinates to preserve inequations. -/
theorem spread_relations (k : Type*) [Field k] [IsAlgClosed k]
    {L ι : Type*} [Field L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L] [Algebra.IsAlgebraic (RatFunc k) L]
    [Fintype ι] (x : ι → L) :
    ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
      ∃ z : ι → k, ∀ P : MvPolynomial ι k[X],
        MvPolynomial.eval₂Hom (algebraMap k[X] L) x P = 0 →
        MvPolynomial.eval₂Hom (Polynomial.evalRingHom j) z P = 0 := by
  obtain ⟨b,hb,φ,hφ,he,c,hc⟩ := normalized_model k x
  let B := integralClosure k[X] L
  let C := Localization.Away b
  let : Algebra k B := ((algebraMap k[X] B).comp (algebraMap k k[X])).toAlgebra
  let i : k[X] →ₐ[k] B := { (algebraMap k[X] B) with commutes' := fun _ => rfl }
  have hi : Function.Injective i := by
    intro a d h
    have e : algebraMap k[X] L a = algebraMap k[X] L d :=
      congrArg (fun z : B => (z : L)) h
    rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) L,
        IsScalarTower.algebraMap_apply k[X] (RatFunc k) L d] at e
    exact IsFractionRing.injective k[X] (RatFunc k) ((algebraMap (RatFunc k) L).injective e)
  have hint : i.toRingHom.IsIntegral := by
    intro a
    exact Algebra.IsIntegral.isIntegral a
  obtain ⟨f,hf,hs⟩ := evaluate_local_model (C := C) i hi hint b hb
  refine ⟨f,hf,?_⟩
  intro j hj
  obtain ⟨y,hy,hk⟩ := hs j hj
  let r := (algebraMap B C).comp i.toRingHom
  let E := MvPolynomial.eval₂Hom r c
  have eg : φ.comp E = MvPolynomial.eval₂Hom (algebraMap k[X] L) x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,E,MvPolynomial.eval₂Hom_C]
      exact he (i a)
    · intro a
      simp [E,hc]
  have ey : y.comp r = Polynomial.evalRingHom j := by
    apply Polynomial.ringHom_ext
    · intro a
      exact (hk a).trans (Polynomial.eval_C (x := j)).symm
    · exact hy.trans (Polynomial.eval_X (x := j)).symm
  have es : y.comp E = MvPolynomial.eval₂Hom (Polynomial.evalRingHom j) (y ∘ c) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,E,MvPolynomial.eval₂Hom_C]
      exact DFunLike.congr_fun ey a
    · intro a
      simp [E]
  refine ⟨y ∘ c,?_⟩
  intro P hP
  rw [← eg, RingHom.comp_apply] at hP
  rw [← es, RingHom.comp_apply, hφ (hP.trans (map_zero φ).symm), map_zero]

end Q484.Crystal

