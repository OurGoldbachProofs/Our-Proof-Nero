import SymAvoidDef
open MeasureTheory Filter Topology
open scoped ENNReal
namespace SymPrime

theorem Sieve.first_pos {μ : Measure Ω} (hs : Sieve μ) (hn : ∀ᵐ ω ∂μ, 0 ≤ ω 1) :
    ∀ᵐ ω ∂μ, 0 < ω 1 := by
  obtain ⟨C,hC,h⟩ := hs 1 (by decide)
  have nz : ∀ᵐ ω ∂μ, ω 1 ≠ 0 := by
    apply ae_iff.mpr
    apply nonpos_iff_eq_zero.mp
    have lim : Tendsto (fun t : ℝ => C * ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul (a := C)
        ((ENNReal.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds) (.inr hC))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have p : 0 < t := ht
    have hh := h (fun _ => 0) t p
    rw [pow_one] at hh
    refine (measure_mono ?_).trans hh
    intro ω hw
    have e : ω 1 = 0 := not_ne_iff.mp hw
    exact ⟨fun _ => 1,fun i j ij => (lt_irrefl _ ((Subsingleton.elim i j) ▸ ij)).elim,
      fun _ => Nat.one_pos,fun _ => by simpa [e] using p⟩
  filter_upwards [hn,nz] with ω le ne using lt_of_le_of_ne le (Ne.symm ne)
#print axioms Sieve.first_pos
end SymPrime
