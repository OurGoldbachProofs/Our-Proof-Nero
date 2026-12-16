import Q484.Mixed.ReceiveDenominator

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Smooth

theorem mixMaskReceive {Base F : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {q : ℕ} {x : F} {w : ℝ} (hq : 0 < q)
    (hx : IdealClears (Ideal.span {(q : 𝓞 F)}) x)
    (hw : Real.log (q : ℝ) ≤ w * Real.log 2) :
    ∀ v : ↥(primesOverFinset place (𝓞 F)),
      ‖algebraMap F (receiveField F p place v) x‖ ≤ (2 : ℝ)^w := by
  intro v
  refine (Q484.Mixed.receive_denominator p place v hx q hq.ne'
    (Ideal.subset_span (Set.mem_singleton _))).trans ?_
  refine (padic_integer_inverse_le p (L := ℚ_[p]) hq).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact hw

end Q484.Local
