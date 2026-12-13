import SymDivergence
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ProbabilityTheory
namespace SymPrime
variable {P : Measure Ω} [IsProbabilityMeasure P]

theorem positive_gaps (inv : MeasurePreserving (shift 1) P P)
    (mon : ∀ᵐ ω ∂P, ω 0 = 0 ∧ Monotone ω) (hs : Sieve P) :
    ∀ᵐ ω ∂P, ∀ n : ℤ, ω n < ω (n+1) := by
  have first := hs.first_pos (mon.mono fun x h => h.1.ge.trans (h.2 (show (0:ℤ) ≤ 1 by norm_num)))
  rw [ae_all_iff]
  intro n
  filter_upwards [mon, (stationary_all inv n).quasiMeasurePreserving.ae first] with x h g
  simp only [shift,h.1,add_zero,add_comm (1:ℤ),sub_pos] at g
  exact g

theorem avoid_components (hs : Sieve P) :
    ∀ᵐ x ∂P, ∀ D r q M : ℕ, D+1 < r →
      Tendsto (fun s : ℕ => condExpKernel P (invField (shift 1)) x {ω | near D r q M s ω})
        atTop (𝓝 0) := by
  have le := invField_le (shift 1)
  let K := (condExpKernel P (invField (shift 1))).comap id (measurable_id'' le)
  have eq : K ∘ₘ P = P := by
    ext s hs'
    have e := congrArg (fun ν : Measure Ω => ν s) (condExpKernel_comp_trim (μ := P) le)
    rw [Measure.bind_apply hs' (condExpKernel P (invField (shift 1))).aemeasurable,
      lintegral_trim le ((condExpKernel P (invField (shift 1))).measurable_coe hs')] at e
    rw [Measure.bind_apply hs' K.aemeasurable]
    exact e
  simp only [ae_all_iff]
  intro D r q M h
  let E (s : ℕ) := {ω | near D r q M s ω}
  have m := fun s => K.measurable_coe (near_measurable D r q M s)
  have bound : (∫⁻ x, ∑' s, K x (E s) ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun s => (m s).aemeasurable)]
    convert hs.near_sum D r q M h using 2
    funext s
    exact (Measure.bind_apply (near_measurable D r q M s) K.aemeasurable).symm.trans
      (congrArg (fun ν : Measure Ω => ν (E s)) eq)
  filter_upwards [ae_lt_top (Measurable.tsum m) bound] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
#print axioms positive_gaps
#print axioms avoid_components
end SymPrime
