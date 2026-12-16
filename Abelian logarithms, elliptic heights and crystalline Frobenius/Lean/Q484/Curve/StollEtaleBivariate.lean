import Q484.Curve.ArcImplicit

namespace Q484.Curve
open Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 320000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {S : Type} [CommRing S] [Algebra k[X] S]
    {L : Type} [NontriviallyNormedField L] [Algebra k L]

def stollBaseEval (k : Type) [Field k] [Algebra k L] (z : L) : k[X] →+* L :=
  (aeval z : k[X] →ₐ[k] L).toRingHom

theorem stollBaseAnalytic (a : k[X]) (z : L) :
    AnalyticAt L (fun u : L => stollBaseEval k u a) z := by
  change AnalyticAt L (fun u : L => a.eval₂ (algebraMap k L) u) z
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [eval₂_add]
    exact ha.add hb
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
    exact analyticAt_const.mul (analyticAt_id.pow n)

theorem stollBivariateAnalytic (p : k[X][X]) (b : L) :
    AnalyticAt L (fun u : L × L => p.eval₂ (stollBaseEval k u.1) u.2) (0,b) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    have h : AnalyticAt L (fun u : L × L => stollBaseEval k u.1 a) (0,b) :=
      (stollBaseAnalytic a (0 : L)).comp_of_eq ((ContinuousLinearMap.fst L L L).analyticAt _) rfl
    have h' : AnalyticAt L (fun u : L × L => u.2) (0,b) :=
      (ContinuousLinearMap.snd L L L).analyticAt _
    exact h.mul (h'.pow n)

theorem stollEvalComp (e : S →+* L) (z : L)
    (he : ∀ a : k[X], e (algebraMap k[X] S a) = stollBaseEval k z a)
    (b : S) (p : k[X][X]) :
    e (aeval b p) = p.eval₂ (stollBaseEval k z) (e b) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,eval₂_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,map_mul,he,map_pow,
      eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]

theorem stollStandardLift (P : StandardEtalePresentation k[X] S) (z b : L)
    (hf : P.f.eval₂ (stollBaseEval k z) b = 0)
    (hg : P.g.eval₂ (stollBaseEval k z) b ≠ 0) :
    ∃ e : S →+* L, e P.x = b ∧ ∀ a : k[X], e (algebraMap k[X] S a) = stollBaseEval k z a := by
  letI : Algebra k[X] L := (stollBaseEval k z).toAlgebra
  have hm : P.P.HasMap b := ⟨hf,isUnit_iff_ne_zero.mpr hg⟩
  let e := (P.P.lift b hm).comp P.equivRing.toAlgHom
  refine ⟨e.toRingHom,?_,fun a => e.commutes a⟩
  change P.P.lift b hm (P.equivRing P.x) = b
  rw [P.equivRing_x,P.P.lift_X]


end
end Q484.Curve


