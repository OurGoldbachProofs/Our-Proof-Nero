import Q484.Curve.StollArcQuotient
import Q484.Curve.StollImplicitRoot

namespace Q484.Curve
open Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {S : Type} [CommRing S] [Algebra k[X] S]
    {L : Type} [NontriviallyNormedField L] [Algebra k L]

private theorem stollGraphAnalytic (p : k[X][X]) (g : L → L)
    (ag : AnalyticAt L g 0) :
    AnalyticAt L (fun z => p.eval₂ (stollBaseEval k z) (g z)) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    exact (stollBaseAnalytic a (0 : L)).mul (ag.pow n)

private theorem stollChooseNear {α β : Type} (l : Filter α) (b : β)
    (R : α → β → Prop) (h : ∀ᶠ z in l, ∃ u, R z u) :
    ∃ y : α → β, ∀ᶠ z in l, R z (y z) := by
  classical
  refine ⟨fun z => if hz : ∃ u, R z u then hz.choose else b, ?_⟩
  filter_upwards [h] with z hz
  rw [dif_pos hz]
  exact hz.choose_spec

private theorem stollLiftNear (P : StandardEtalePresentation k[X] S)
    (e : S →+* L) (g : L → L)
    (hf : ∀ᶠ z in 𝓝 (0 : L), P.f.eval₂ (stollBaseEval k z) (g z) = 0)
    (hu : ∀ᶠ z in 𝓝 (0 : L), P.g.eval₂ (stollBaseEval k z) (g z) ≠ 0) :
    ∃ y : L → S →+* L, ∀ᶠ z in 𝓝 (0:L), y z P.x = g z ∧
      ∀ a : k[X], y z (algebraMap k[X] S a) = stollBaseEval k z a := by
  apply stollChooseNear (𝓝 (0 : L)) e (fun z u => u P.x = g z ∧
    ∀ a : k[X], u (algebraMap k[X] S a) = stollBaseEval k z a)
  filter_upwards [hf,hu] with z hz h
  exact stollStandardLift P z (g z) hz h

theorem stollStandardArc [CharZero L] [CompleteSpace L]
    (P : StandardEtalePresentation k[X] S) (e : S →+* L)
    (he : ∀ a : k[X], e (algebraMap k[X] S a) = stollBaseEval k (0 : L) a) :
    ∃ y : L → S →+* L, (∀ a, y 0 a = e a) ∧
      (∀ a, AnalyticAt L (fun z => y z a) 0) ∧
      ∀ᶠ z in 𝓝 (0 : L), ∀ a : k[X], y z (algebraMap k[X] S a) = stollBaseEval k z a := by
  obtain ⟨g,ag,hg,hf'⟩ := stollImplicitRoot P e he
  let v : k[X][X] → L → L := fun (p : k[X][X]) (z : L) => p.eval₂ (stollBaseEval k z) (g z)
  have av (p : k[X][X]) : AnalyticAt L (v p) 0 :=
    stollGraphAnalytic p g ag
  have hv (p : k[X][X]) : v p 0 = e (aeval P.x p) := by
    unfold v
    rw [hg]
    exact (stollEvalComp e 0 he P.x p).symm
  have hn : v P.g 0 ≠ 0 := by rw [hv]; exact (P.hasMap.2.map e).ne_zero
  obtain ⟨y,hy⟩ := stollLiftNear P e g hf' ((av P.g).continuousAt.eventually_ne hn)
  have ev (p : k[X][X]) : (fun z => y z (aeval P.x p)) =ᶠ[𝓝 0] v p := by
    filter_upwards [hy] with z hz
    exact (stollEvalComp (y z) z hz.2 P.x p).trans (congrArg (p.eval₂ (stollBaseEval k z)) hz.1)
  have H := stollArcQuotient P e v y av hv hn ev
  exact ⟨y,fun a => (H a).1,fun a => (H a).2,hy.mono fun _ h => h.2⟩


end
end Q484.Curve

