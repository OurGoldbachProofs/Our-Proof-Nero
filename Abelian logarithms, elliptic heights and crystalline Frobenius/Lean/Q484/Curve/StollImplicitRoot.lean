import Q484.Curve.StollEtaleBivariate

namespace Q484.Curve
open Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {S : Type} [CommRing S] [Algebra k[X] S]
    {L : Type} [NontriviallyNormedField L] [Algebra k L]

theorem stollImplicitRoot [CharZero L] [CompleteSpace L]
    (P : StandardEtalePresentation k[X] S) (e : S →+* L)
    (he : ∀ a : k[X], e (algebraMap k[X] S a) = stollBaseEval k (0 : L) a) :
    ∃ g : L → L, AnalyticAt L g 0 ∧ g 0 = e P.x ∧
      ∀ᶠ z in 𝓝 (0 : L), P.f.eval₂ (stollBaseEval k z) (g z) = 0 := by
  let b := e P.x
  let f : L × L → L := fun v : L × L => P.f.eval₂ (stollBaseEval k v.1) v.2
  have hf : f (0,b) = 0 :=
    (stollEvalComp e 0 he P.x P.f).symm.trans ((congrArg e P.hasMap.1).trans (map_zero e))
  have hd : deriv (fun w => f (0,w)) b ≠ 0 := by
    have eq : (fun w => f (0,w)) = fun w => (P.f.map (stollBaseEval k (0:L))).eval w := by
      funext w
      simp only [f,eval_map]
    rw [eq,((P.f.map (stollBaseEval k (0:L))).hasDerivAt b).deriv,derivative_map,eval_map]
    unfold b
    rw [← stollEvalComp e 0 he]
    exact (P.hasMap.isUnit_derivative_f.map e).ne_zero
  exact arcImplicit f b (stollBivariateAnalytic P.f b) hf hd

end
end Q484.Curve

