import Q484.Crystal.TraceTransportPowerComplete

namespace Q484.Crystal
open MvPowerSeries

theorem trace_transport_power_congr {R σ : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (r : ℕ) (h : ∀ a : R, a^(p^r)-a ∈ Ideal.span {(p:R)})
    (x : MvPowerSeries σ R) :
    expand (p^r) (pow_ne_zero r hp.ne_zero) x - x^(p^r) ∈
      Ideal.span {(p : MvPowerSeries σ R)} := by
  let I := Ideal.span {(p:R)}
  let f := Ideal.Quotient.mk I
  have zero : MvPowerSeries.map f (expand (p^r) (pow_ne_zero r hp.ne_zero) x - x^(p^r)) = 0 := by
    rw [map_sub, sub_eq_zero, MvPowerSeries.map_expand, map_pow]
    rcases subsingleton_or_nontrivial (R ⧸ I) with hs | hn
    · apply MvPowerSeries.ext
      intro m
      exact Subsingleton.elim _ _
    have hc : CharP (R ⧸ I) p := by
      apply (CharP.charP_iff_prime_eq_zero hp).mpr
      rw [← map_natCast f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hp' : Fact p.Prime := ⟨hp⟩
    have e : iterateFrobenius (R ⧸ I) p r = RingHom.id _ := by
      apply RingHom.ext
      intro a
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [iterateFrobenius_def, RingHom.id_apply, ← map_pow]
      exact Ideal.Quotient.eq.mpr (h b)
    simpa only [e, MvPowerSeries.map_id, RingHom.id_apply] using
      MvPowerSeries.map_iterateFrobenius_expand p hp.ne_zero (MvPowerSeries.map f x) r
  have hm := trace_transport_power_mem_iff (p:R) 1
    (expand (p^r) (pow_ne_zero r hp.ne_zero) x - x^(p^r))
  simp only [map_natCast,pow_one] at hm
  apply hm.mpr
  intro m
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [MvPowerSeries.coeff_map,map_zero] using congrArg (coeff m) zero

end Q484.Crystal
