import Q473Plus.Lie.ChartSolution
import Q473Plus.Lie.ApproxSound
namespace Q473Plus.Lie.Greenberg
open Polynomial

theorem integral_solve {R K E : Type} [CommRing R] [IsDomain R] [Field K] [Field E]
    [Algebra R E] [FaithfulSMul R E] [Algebra K E] [IsAlgClosed E]
    [Algebra.IsAlgebraic K E] (M : R[X]) (hm : M.Monic) (hd : 0 < M.natDegree) :
    ∃ z : integralClosure R E, eval₂ (algebraMap R (integralClosure R E)) z M = 0 := by
  obtain ⟨z,hz,hi,_⟩ := integral_root (K := K) (E := E) M hm hd
  refine ⟨⟨z,hi⟩,?_⟩
  let j := (integralClosure R E).val.toRingHom
  apply (show Function.Injective j from Subtype.val_injective)
  rw [map_zero,hom_eval₂]
  exact hz

theorem approximate_forms {A ι τ S : Type} [CommRing A] [CommRing S]
    [DecidableEq A] [DecidableEq A[X]] [Fintype ι] [Fintype τ]
    {p : ℕ} [Fact p.Prime] (i : ℤ_[p] →+* S)
    (roots : ∀ M : Polynomial ℤ_[p], M.Monic → 0 < M.natDegree → ∃ z, eval₂ i z M = 0)
    (a : τ → Option ι → Option ι → A) (f : A) (F : Finset A)
    (T : ApproxTree A (ChartCode A ι τ))
    (cert : ApproxTree.check (chartTest a) f F T = true)
    (ev : A →+* ℤ_[p]) (t : ℕ) (hf : ¬ (p : ℤ_[p])^(t+1) ∣ ev f)
    (hx : ∀ b ∈ F, (p : ℤ_[p])^(T.threshold*(t+1)) ∣ ev b) :
    ∃ s, 1 ≤ s ∧ s ≤ T.threshold*(t+1) ∧
      ∃ y : ι → S, ∀ j, (i p)^(12*s) ∣ form (a j) (i.comp ev) ((i p)^s) y := by
  refine ApproxTree.verified (chartTest a) f ev
    (fun s => ∃ y : ι → S, ∀ j, (i p)^(12*s) ∣ form (a j) (i.comp ev) ((i p)^s) y)
    ?_ T F cert t hf hx
  intro G q d hd s _ deep hq
  have hc := (chartTest_iff _ _ _ _).mp hd
  have hm : d.1.Monic := hc.1
  obtain ⟨z,hz⟩ := roots (d.1.map ev) (hm.map ev)
    (by rw [hm.natDegree_map]; exact hc.2.1)
  rw [eval₂_map] at hz
  refine chart_solution a G q d hd (i.comp ev) (i p) z hz s
    (chart_divisor i (ev q) p s hq) ?_
  intro b hb
  rw [← map_pow]
  exact map_dvd i (deep b hb)

end Q473Plus.Lie.Greenberg
