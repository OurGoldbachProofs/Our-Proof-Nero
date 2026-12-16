import Q484.Curve.StollEtaleBivariate

namespace Q484.Curve
open Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {S : Type} [CommRing S] [Algebra k[X] S]
    {L : Type} [NontriviallyNormedField L] [Algebra k L]

theorem stollArcQuotient [CharZero L] [CompleteSpace L]
    (P : StandardEtalePresentation k[X] S) (e : S →+* L)
    (v : k[X][X] → L → L) (y : L → S →+* L)
    (av : ∀ p, AnalyticAt L (v p) 0)
    (hv : ∀ p, v p 0 = e (aeval P.x p))
    (hn : v P.g 0 ≠ 0)
    (ev : ∀ p : k[X][X], (fun z => y z (aeval P.x p)) =ᶠ[𝓝 0] v p)
    (a : S) : y 0 a = e a ∧ AnalyticAt L (fun z => y z a) 0 := by
    obtain ⟨p,n,hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
    have eq : (fun z => y z a) =ᶠ[𝓝 0] fun z => v p z / v P.g z ^ n := by
      filter_upwards [ev p,ev P.g,(av P.g).continuousAt.eventually_ne hn] with z h₁ h₂ h₃
      apply (eq_div_iff (pow_ne_zero n h₃)).mpr
      rw [← h₂,← h₁,← map_pow,← map_mul,hp]
    refine ⟨eq.self_of_nhds.trans ?_,((av p).div ((av P.g).pow n) (pow_ne_zero n hn)).congr eq.symm⟩
    apply (div_eq_iff (pow_ne_zero n hn)).mpr
    rw [hv,hv,← map_pow,← map_mul,hp]

end
end Q484.Curve

