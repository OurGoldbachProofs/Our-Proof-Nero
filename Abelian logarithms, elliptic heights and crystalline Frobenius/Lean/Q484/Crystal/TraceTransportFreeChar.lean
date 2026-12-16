import Q484.Crystal.TraceTransportPDTower

namespace Q484.Crystal
variable {R : Type*} [CommRing R] {D₀ : Ideal R}

theorem trace_transport_char_of_extended (A : Type*) [CommRing A] [Nontrivial A] [Algebra R A]
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0) (mem : (p:R) ∈ D₀)
    (h : DividedPowers (D₀.map (algebraMap R A))) :
    CharP (A ⧸ D₀.map (algebraMap R A)) p := by
  haveI : Nontrivial (A ⧸ D₀.map (algebraMap R A)) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro eq
    have one : (1:A) ∈ D₀.map (algebraMap R A) := by rw [eq]; trivial
    obtain ⟨m,hm⟩ := (trace_transport_pd_level A hp hn h).2 1 one
    exact one_ne_zero ((one_pow m).symm.trans hm)
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (Ideal.Quotient.mk (D₀.map (algebraMap R A)))]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← map_natCast (algebraMap R A)]
  exact Ideal.mem_map_of_mem _ mem

end Q484.Crystal
