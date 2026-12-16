import Q484.Curve.KernelRank
import Q484.Curve.PointTrace
import Q484.Curve.EllipticAction

namespace Q484.Curve
noncomputable section

variable {K F : Type*} [Field K] [Field F] [CharZero K] [CharZero F]
  [DecidableEq K] [DecidableEq F]
  (tr : (descentCurve K).Point →+ (descentCurve ℚ).Point)
  (ι : Fin 5 → K →+* F)
  (hs : ∀ P, descentPointMap (algebraMap ℚ F) (tr P) = ∑ j, descentPointMap (ι j) P)

def kernelEmbedding : tr.ker →+ geometricTrace (descentCurve F).Point where
  toFun x := ⟨fun j => descentPointMap (ι j) x.val, by
    change ∑ j, descentPointMap (ι j) x.val = 0
    rw [← hs, show tr x.val = 0 from x.property, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext j
    exact map_zero (descentPointMap (ι j))
  map_add' := by
    intro x y
    apply Subtype.ext
    funext j
    exact map_add (descentPointMap (ι j)) x.val y.val

theorem kernelEmbedding_injective : Function.Injective (kernelEmbedding tr ι hs) := by
  intro x y h
  apply Subtype.ext
  apply descentPointMap_injective (ι 0)
  exact congrArg (fun z : geometricTrace (descentCurve F).Point => z.val 0) h

theorem kernelEmbedding_rank (hr : Module.finrank ℤ tr.ker = 2) :
    Module.finrank ℤ (kernelEmbedding tr ι hs).range = 2 := by
  let e := (kernelEmbedding tr ι hs).toIntLinearMap
  have he := (LinearEquiv.ofInjective e (kernelEmbedding_injective tr ι hs)).finrank_eq
  exact he.symm.trans hr

theorem rankTwoInfinite {A : Type*} [AddCommGroup A] (Γ : AddSubgroup A)
    (hr : Module.finrank ℤ Γ = 2) :
    ∃ x ∈ Γ, ∀ n : ℕ, 0 < n → n • x ≠ 0 := by
  have lt : Module.rank ℤ (⊥ : Submodule ℤ Γ) < Module.rank ℤ Γ := by
    rw [rank_bot]
    apply pos_iff_ne_zero.mpr
    intro h
    unfold Module.finrank at hr
    simp [h] at hr
  obtain ⟨x,hx⟩ := Submodule.exists_smul_notMem_of_rank_lt lt
  refine ⟨x.val,x.property,fun n hn he => hx (n : ℤ) (by omega) ?_⟩
  have hz : n • x = 0 := Subtype.ext he
  simpa using hz

theorem kernelEmbedding_fixed (c : F ≃+* F) (p : Equiv.Perm (Fin 5))
    (hc : ∀ j, c.toRingHom.comp (ι (p j)) = ι j) :
    ∀ x ∈ (kernelEmbedding tr ι hs).range, ∀ j, ellipticConj c (x.val (p j)) = x.val j := by
  have act (x : (descentCurve F).Point) :
      ellipticConj c x = descentPointMap c.toRingHom x := by cases x <;> rfl
  rintro _ ⟨x,rfl⟩ j
  change ellipticConj c (descentPointMap (ι (p j)) x.val) = descentPointMap (ι j) x.val
  rw [act, descentPointMap_comp, hc]

theorem kernelEmbedding_strict {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V]
    (hr : Module.finrank ℤ tr.ker = 2)
    (i : F) (hi : i^2 = -1) (c : F ≃+* F) (hc : c i = -i)
    (p : Equiv.Perm (Fin 5)) (hp : ∀ j, c.toRingHom.comp (ι (p j)) = ι j)
    (L : (descentCurve F).Point →+ V) (a : k)
    (scalar : ∀ x, L (ellipticCM i hi x) = a • L x) :
    divisionSet (kernelEmbedding tr ι hs).range ⊂
      logPreimage (kernelEmbedding tr ι hs).range (traceLog L) k := by
  obtain ⟨x,hx,hInfiniteOrder⟩ := rankTwoInfinite _ (kernelEmbedding_rank tr ι hs hr)
  exact ellipticTrace_strict _ i hi c hc p (kernelEmbedding_fixed tr ι hs c p hp)
    x hx hInfiniteOrder L a scalar

end
end Q484.Curve


