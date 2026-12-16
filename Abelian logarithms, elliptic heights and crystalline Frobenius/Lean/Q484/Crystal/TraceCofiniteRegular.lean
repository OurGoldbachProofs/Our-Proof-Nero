import Q484.Crystal.TraceFunctionGerm
import Q484.Crystal.PrimeToPChart
import Q484.Crystal.TraceTranscendental

namespace Q484.Crystal
open Filter HahnSeries WeierstrassCurve.Affine

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem trace_expansion_value {w : LaurentSeries L} {x : L}
    (h : traceExpansion w x) : w.coeff 0 = x := by
  obtain ⟨a,rfl,ha⟩ := h
  change (a : LaurentSeries L).coeff 0 = x
  simpa [PowerSeries.coeff_coe] using ha

private theorem trace_cofinite_scalar (f : U →ₐ[L] LaurentSeries L)
    (R : Subalgebra L U) (x : L) :
    (f ((algebraMap L R x : R) : U)).coeff 0 = x := by
  change (f (algebraMap L U x)).coeff 0 = x
  rw [f.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  simp

set_option maxHeartbeats 1000000 in
theorem trace_cofinite_regular (V : WeierstrassCurve.Affine L)
    (F : V.Point → U →ₐ[L] LaurentSeries L)
    (R : Subalgebra L U) [IsNoetherianRing R] [Ring.DimensionLEOne R]
    [IsFractionRing R U] (u v : R)
    (hR : R = Algebra.adjoin L ({(u : U),(v : U)} : Set U))
    (expansion : ∀ x y : L, ∀ hp : V.Nonsingular x y,
      traceExpansion (F (Point.some x y hp) u) x ∧ traceExpansion (F (Point.some x y hp) v) y)
    (z : U) : ∀ᶠ P in cofinite, 0 ≤ (F P z).order := by
  classical
  have reg (P : V.Point) (hP : P ≠ 0) (a : R) : 0 ≤ (F P a).order := by
    have incl : R ≤ traceRegular F {0} := by
      conv_lhs => rw [hR]
      apply Algebra.adjoin_le
      intro b hb q hq
      cases q with
      | zero => exact (hq rfl).elim
      | some x y hp =>
        rcases Set.mem_insert_iff.mp hb with rfl|hb
        · exact trace_expansion_regular _ _ (expansion x y hp).1
        obtain rfl := Set.mem_singleton_iff.mp hb
        exact trace_expansion_regular _ _ (expansion x y hp).2
    exact incl a.property P hP
  let ev (P : V.Point) (hP : P ≠ 0) : R →+* L := {
    toFun a := (F P a).coeff 0
    map_zero' := by simp
    map_one' := by simp
    map_add' := by intro a b; simp [coeff_add]
    map_mul' := by
      intro a b
      change (F P ((a : U) * (b : U))).coeff 0 = _
      rw [map_mul, trace_coeff_zero_mul _ _ (reg P hP a) (reg P hP b)]
  }
  let I (P : V.Point) := if h : P ≠ 0 then RingHom.ker (ev P h) else ⊥
  have sep (p q : V.Point) (hp : p ≠ 0) (hq : q ≠ 0) (he : I p = I q)
      (a : R) : (F p a).coeff 0 = (F q a).coeff 0 := by
    simp only [I, dif_pos hp, dif_pos hq] at he
    let c := (F p a).coeff 0
    have h : a - algebraMap L R c ∈ RingHom.ker (ev p hp) := by
      rw [RingHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr (trace_cofinite_scalar (F p) R c).symm
    rw [he, RingHom.mem_ker, map_sub, sub_eq_zero] at h
    exact ((trace_cofinite_scalar (F q) R c).symm.trans h.symm)
  obtain ⟨a,b,hb,hz⟩ := IsFractionRing.div_surjective R z
  have bn : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let bad := {P : V.Point | P ≠ 0 ∧ (F P b).coeff 0 = 0}
  have fin : bad.Finite := by
    refine Set.Finite.of_injOn (f := I) ?_ ?_
      (Ideal.span ({b} : Set R)).finite_minimalPrimes_of_isNoetherianRing
    · rintro p ⟨hp,h⟩
      simp only [I, dif_pos hp]
      haveI := RingHom.ker_isPrime (ev p hp)
      apply Ideal.mem_minimalPrimes_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp bn)
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact h
    · rintro p ⟨hp,_⟩ q ⟨hq,_⟩ he
      have hx := sep p q hp hq he u
      have hy := sep p q hp hq he v
      cases p with
      | zero => exact (hp rfl).elim
      | some x y h =>
        cases q with
        | zero => exact (hq rfl).elim
        | some r s k =>
          rw [trace_expansion_value (expansion x y h).1,
            trace_expansion_value (expansion r s k).1] at hx
          rw [trace_expansion_value (expansion x y h).2,
            trace_expansion_value (expansion r s k).2] at hy
          subst r
          subst s
          rfl
  rw [Filter.eventually_cofinite]
  apply (fin.insert 0).subset
  intro p hn
  by_contra h
  have hp : p ≠ 0 := fun e => h (Or.inl e)
  have hc : (F p b).coeff 0 ≠ 0 := fun e => h (Or.inr ⟨hp,e⟩)
  have ho := le_antisymm (order_le_of_coeff_ne_zero hc) (reg p hp b)
  apply hn
  by_cases hzero : F p z = 0
  · simp [hzero]
  have hbn : (b : U) ≠ 0 := fun e => bn (Subtype.ext e)
  change (a : U) / (b : U) = z at hz
  have hmul := congrArg (F p) ((div_eq_iff hbn).mp hz)
  rw [map_mul] at hmul
  have ha := reg p hp a
  have hfb : F p b ≠ 0 := by
    intro e
    exact hc (by rw [e]; simp)
  rw [hmul, order_mul hzero hfb, ho, add_zero] at ha
  exact ha

open Polynomial in
theorem trace_cofinite_regular_curve (V : WeierstrassCurve.Affine L)
    (F : V.Point → U →ₐ[L] LaurentSeries L)
    (R : Subalgebra L U) [IsFractionRing R U] (u v : R)
    (hR : R = Algebra.adjoin L ({(u : U),(v : U)} : Set U))
    (src : (v : U)^2 + algebraMap L U V.a₁*(u : U)*(v : U) + algebraMap L U V.a₃*(v : U) =
      (u : U)^3 + algebraMap L U V.a₂*(u : U)^2 + algebraMap L U V.a₄*(u : U) + algebraMap L U V.a₆)
    (expansion : ∀ x y : L, ∀ hp : V.Nonsingular x y,
      traceExpansion (F (Point.some x y hp) u) x ∧ traceExpansion (F (Point.some x y hp) v) y)
    (ou : (F 0 u).order = -2) (z : U) : ∀ᶠ P in cofinite, 0 ≤ (F P z).order := by
  classical
  have hfg : R.FG := by
    refine ⟨{(u : U), (v : U)}, ?_⟩
    simpa using hR.symm
  letI : Algebra.FiniteType L R := R.fg_iff_finiteType.mp hfg
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing L R
  obtain ⟨e,_,_⟩ := primeToPChartEquiv V (u : U) (v : U)
    (trace_transcendental (F 0) (u : U) ou) src
  letI : Algebra.IsIntegral L[X] V.CoordinateRing :=
    AdjoinRoot.isIntegral_of_monic monic_polynomial
  letI : Ring.DimensionLEOne V.CoordinateRing :=
    Ring.DimensionLEOne.of_isIntegral L[X] V.CoordinateRing
  letI : Ring.DimensionLEOne R :=
    Ring.DimensionLEOne.of_ringEquiv ((Subalgebra.equivOfEq _ _ hR).trans e.symm).toRingEquiv
  exact trace_cofinite_regular V F R u v hR expansion z

end Q484.Crystal
