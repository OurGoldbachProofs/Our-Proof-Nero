import Q484.Crystal.TraceExpansionPoint

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Crystal

set_option maxHeartbeats 1200000 in
theorem sigma_finite_chart {K : Type*} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]
    (u w : LaurentSeries K) (ou : u.order = -2) (ow : w.order = -3)
    (src : (E.map (algebraMap K (LaurentSeries K))).toAffine.Equation u w)
    (x y : K) (h : E.toAffine.Nonsingular x y) :
    ∃ r s : LaurentSeries K,
      (E.map (algebraMap K (LaurentSeries K))).toAffine.Nonsingular r s ∧
      chordEquations (E.map (algebraMap K (LaurentSeries K))) u w
        (algebraMap K (LaurentSeries K) x) (algebraMap K (LaurentSeries K) y) r s ∧
      traceExpansion r x ∧ traceExpansion s y := by
  classical
  have hn : u ≠ algebraMap K (LaurentSeries K) x := by
    intro he
    have hr : 0 ≤ u.order := by
      rw [he]
      exact trace_expansion_regular _ _ (trace_expansion_point _ x (Or.inl (sub_self _)))
    omega
  have hp := (E.map (algebraMap K (LaurentSeries K))).toAffine.equation_iff_nonsingular.mp src
  have hq := (E.map (algebraMap K (LaurentSeries K))).toAffine.equation_iff_nonsingular.mp
    (h.1.map (algebraMap K (LaurentSeries K)))
  obtain ⟨r,s,hr,_,hc⟩ := chord_sum_affine hp hq hn
  exact ⟨r,s,hr,hc,trace_expansion_chord E.toAffine (AlgHom.id K (LaurentSeries K))
    u w x y r s ou ow src h.1 hr.1 hc⟩

theorem sigma_finite_chart_series {K : Type*} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]
    (u w : LaurentSeries K) (ou : u.order = -2) (ow : w.order = -3)
    (src : (E.map (algebraMap K (LaurentSeries K))).toAffine.Equation u w)
    (x y : K) (h : E.toAffine.Nonsingular x y) :
    ∃ a b : PowerSeries K, PowerSeries.constantCoeff a = x ∧ PowerSeries.constantCoeff b = y ∧
      (E.map (algebraMap K (PowerSeries K))).toAffine.Equation a b ∧
      chordEquations (E.map (algebraMap K (LaurentSeries K))) u w
        (algebraMap K (LaurentSeries K) x) (algebraMap K (LaurentSeries K) y)
        (algebraMap (PowerSeries K) (LaurentSeries K) a)
        (algebraMap (PowerSeries K) (LaurentSeries K) b) := by
  obtain ⟨r,s,hr,hc,⟨a,rfl,ha⟩,⟨b,rfl,hb⟩⟩ := sigma_finite_chart E u w ou ow src x y h
  refine ⟨a,b,ha,hb,?_,hc⟩
  rw [equation_iff]
  apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
  have he := hr.1
  rw [equation_iff] at he
  have hconst (c : K) : algebraMap (PowerSeries K) (LaurentSeries K)
      (algebraMap K (PowerSeries K) c) = algebraMap K (LaurentSeries K) c := by
    change ((PowerSeries.C c : PowerSeries K) : LaurentSeries K) = _
    ext i
    rw [PowerSeries.coeff_coe, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    by_cases hi : i = 0
    · subst i
      simp
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
      split_ifs
      · rfl
      · simp [PowerSeries.coeff_C, hi, Ne.symm hi]
  simp only [WeierstrassCurve.map, map_add, map_mul, map_pow, hconst] at he ⊢
  exact he

end Q484.Signed
