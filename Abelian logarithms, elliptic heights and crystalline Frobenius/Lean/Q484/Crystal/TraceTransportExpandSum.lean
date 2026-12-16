import Q484.Crystal.TraceTransportMul
import Q484.Crystal.TraceTransportCoeff

namespace Q484.Crystal
open MvPowerSeries

theorem trace_transport_expand_sum {σ K : Type*} [NormedField K]
    (q : ℕ) (hq : q ≠ 0) (t : σ → K) (f : MvPowerSeries σ K)
    (hf : Summable (traceTransportTerm (fun i => t i ^ q) f)) :
    HasSum (traceTransportTerm t (expand q hq f))
      (∑' d, traceTransportTerm (fun i => t i ^ q) f d) := by
  classical
  have hi : Function.Injective (fun d : σ →₀ ℕ => q • d) := by
    intro d e h
    ext i
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq)
    simpa only [Finsupp.smul_apply, smul_eq_mul] using
      congrArg (fun a : σ →₀ ℕ => a i) h
  have hz : ∀ d, d ∉ Set.range (fun e : σ →₀ ℕ => q • e) →
      traceTransportTerm t (expand q hq f) d = 0 := by
    intro d hd
    rcases trace_transport_coeff q hq f d with h | ⟨e, he, _⟩
    · simp [traceTransportTerm, h]
    · exact (hd ⟨e, he⟩).elim
  apply (hi.hasSum_iff hz).mp
  have he : (traceTransportTerm t (expand q hq f)) ∘ (fun d : σ →₀ ℕ => q • d) =
      traceTransportTerm (fun i => t i ^ q) f := by
    funext d
    have hs : (q • d).support = d.support := by
      ext i
      simp [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, hq]
    simp only [Function.comp_apply, traceTransportTerm, coeff_expand_smul,
      Finsupp.prod, hs, Finsupp.smul_apply, smul_eq_mul, pow_mul]
  rw [he]
  exact hf.hasSum

end Q484.Crystal
