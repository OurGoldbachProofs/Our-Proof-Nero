import Q484.Curve.DVROrders

namespace Q484.Curve

variable {k R : Type*} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra k R] (π : R) (irr : Irreducible π) (expand : R →ₐ[k] PowerSeries k)
    (param : expand π = PowerSeries.X) (r : R) (n : ℕ)

include irr param

theorem stollDVRTruncation :
    π ^ n ∣ r - ∑ i ∈ Finset.range n, algebraMap k R (PowerSeries.coeff i (expand r)) * π ^ i := by
  apply (dvr_vanishing_iff irr expand param _ _).mpr
  intro j hj
  simp only [map_sub,map_sum,map_mul,map_pow,AlgHom.commutes,param,PowerSeries.algebraMap_eq,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

theorem stollDVRRemainder :
    π ^ (n+1) ∣ r - ∑ i ∈ Finset.range (n+1),
      algebraMap k R (PowerSeries.coeff i (expand r)) * π ^ i :=
  stollDVRTruncation π irr expand param r (n+1)

theorem stollDVRRemainder_exists :
    ∃ s : R, r = (∑ i ∈ Finset.range (n+1),
      algebraMap k R (PowerSeries.coeff i (expand r)) * π ^ i) + π ^ (n+1) * s := by
  obtain ⟨s,hs⟩ := stollDVRRemainder π irr expand param r n
  exact ⟨s,(sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)⟩

end Q484.Curve
