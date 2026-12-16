import Q484.Mixed.CompletionEquiv
import Q484.Mixed.ReceiveNorm
import Q484.Mixed.ClosureField
import Q484.Division.Receive

namespace Q484.Mixed
open Q484.Division NumberField IsDedekindDomain

theorem receiveEquiv {K F L : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [NormedField L] [CompleteSpace L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))) (σ : F →ₐ[K] L)
    (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (hc : ∀ x : F, ‖σ x‖ ≤ 1 → (vPrime (NeZero.ne place) v).valuation F x ≤ 1) :
    ∃ e : receiveField F p place v ≃+* closureField σ, Isometry e ∧
      ∀ a : F, e (algebraMap F (receiveField F p place v) a) = closureFieldMap σ a := by
  letI := closureField_complete σ
  exact completionEquiv (algebraMap F (receiveField F p place v)) (closureFieldMap σ).toRingHom
    (receive_dense F p place v) (closureFieldMap_dense σ)
    (fun a => (receiveNorm p place v σ hn hc a).symm)

end Q484.Mixed
