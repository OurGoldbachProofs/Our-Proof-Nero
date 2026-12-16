import Q484.FourierCut.FamilyAnalyticBox
import Q484.FourierCut.FamilyAtlas
import Q484.FourierCut.FamilyLipschitz
import Q484.FourierCut.FamilyScale
import Q484.Tubes.NonzeroGerm
import Q484.Tubes.RealLabels

namespace Q484.FourierCut
open Q484.Tubes Q484.Scales Filter Topology

set_option maxHeartbeats 2200000

theorem family_distribution {d : ℕ} (hd : 0 < d)
    (F : (Fin d → ℂ) → ℝ)
    (hloc : ∀ x, ∃ (w : (Fin d → ℂ) → ℝ) (h : (Fin d → ℂ) → ℂ),
      ContDiffAt ℝ 1 w x ∧ 0 < w x ∧ AnalyticAt ℂ h x ∧
      ∀ᶠ y in 𝓝 x, F y = w y * ‖h y‖)
    (M : (ℂ × (Fin d → ℂ)) →L[ℂ] (Fin d → ℂ))
    (hne : ∀ a : ℝ, ∃ y, F (M ((a : ℂ),complexify y)) ≠ 0)
    :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
        (∀ i ∈ s, F (M ((t : ℂ),complexify (gridPoint (e i)))) ≤ η) →
        s.card ≤ ⌊K * (R ^ (41 : ℝ))⁻¹ * (N : ℝ)^d⌋₊ := by
  cases d with
  | zero => omega
  | succ n =>
    let P := fun p : ℝ × (Fin (n+1) → ℝ) => M ((p.1 : ℂ),complexify p.2)
    let Q := fun p : ℝ × (Fin (n+1) → ℂ) => M ((p.1 : ℂ),p.2)
    let f := fun (a : ℝ) (x : Fin (n+1) → ℝ) => F (P (a,x))
    have hp : ContDiff ℝ 1 P := by
      have hc : ContDiff ℝ 1 (fun p : ℝ × (Fin (n+1) → ℝ) =>
          ((p.1 : ℂ),complexify p.2)) := by
        let L : (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+1) → ℂ) :=
          ContinuousLinearMap.pi (fun i => Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj i : (Fin (n+1) → ℝ) →L[ℝ] ℝ))
        exact (Complex.ofRealCLM.prodMap L).contDiff
      exact (M.restrictScalars ℝ).contDiff.comp hc
    have hq : Continuous Q := by unfold Q; fun_prop
    have ha (a : ℝ) (z : Fin (n+1) → ℂ) : AnalyticAt ℂ (fun y => Q (a,y)) z := by
      change AnalyticAt ℂ (fun y => M ((a : ℂ), y)) z
      have hpair : AnalyticAt ℂ (fun y : Fin (n+1) → ℂ => ((a : ℂ),y)) z := by
        have hh := (show AnalyticAt ℂ (fun _ : Fin (n+1) → ℂ =>
          ((a : ℂ),(0 : Fin (n+1) → ℂ))) z from analyticAt_const).add
            ((ContinuousLinearMap.inr ℂ ℂ (Fin (n+1) → ℂ)).analyticAt z)
        have he : ((fun _ : Fin (n+1) → ℂ => ((a : ℂ),(0 : Fin (n+1) → ℂ))) +
            ⇑(ContinuousLinearMap.inr ℂ ℂ (Fin (n+1) → ℂ))) =
            (fun y => ((a : ℂ),y)) := by
          funext y
          change ((a : ℂ) + 0, (0 : Fin (n+1) → ℂ) + y) = _
          rw [add_zero,zero_add]
        rw [← he]
        exact hh
      exact (M.analyticAt _).comp (f := fun y => ((a : ℂ),y)) hpair
    obtain ⟨g,L,hg,he⟩ := family_lipschitz f (by
      intro p
      obtain ⟨w,H,hw,_,hh,hf⟩ := hloc (P p)
      have hr : AnalyticAt ℝ H (P p) := hh.restrictScalars
      exact ⟨w ∘ P,H ∘ P,hw.comp p hp.contDiffAt,hr.contDiffAt.comp p hp.contDiffAt,
        (hp.continuous.tendsto p).eventually hf⟩)
    have hn (a : ℝ) (x : Fin (n+1) → ℝ) : ¬ f a =ᶠ[𝓝 x] 0 := by
      apply nonzero_germ (f a) _ (hne a)
      intro y
      obtain ⟨w,H,hw,hpos,hh,hf⟩ := hloc (P (a,y))
      have ht : Tendsto (fun z => P (a,z)) (𝓝 y) (𝓝 (P (a,y))) :=
        (hp.continuous.comp (continuous_const.prodMk continuous_id)).tendsto _
      have hh' : AnalyticAt ℂ (fun z => H (Q (a,z))) (complexify y) :=
        hh.comp (f := fun z => Q (a,z)) (ha a (complexify y))
      exact ⟨fun z => w (P (a,z)),fun z => H (P (a,z)),
        analytic_real_labels (x := y) (h := fun z => H (Q (a,z))) hh',
        ht.eventually ((hw.continuousAt.eventually (lt_mem_nhds hpos)).and hf)⟩
    have hcount := family_uniform_count (X := Fin n → ℝ) g L 41 L.coe_nonneg (by norm_num)
      (fun t _ x y => (le_abs_self _).trans (by
        rw [← Real.dist_eq]; exact (hg t).dist_le_mul x y)) (by
        intro a ha' x hx
        obtain ⟨w,H,hw,hpos,hh,hf⟩ := hloc (P (a,x))
        have he' := he a ha' x hx
        apply family_analytic_box g (fun t => (hg t).continuous.measurable)
          a x (H ∘ Q) _ _ (w ∘ P) (hw.continuousAt.comp hp.continuous.continuousAt) hpos
        · filter_upwards [he',(hp.continuous.tendsto (a,x)).eventually hf] with y hy hy'
          exact hy.trans hy'
        · filter_upwards [(hq.tendsto (a,complexify x)).eventually hh.eventually_analyticAt] with p hH
          exact ⟨hH.continuousAt.comp hq.continuousAt,
            hH.comp (f := fun z => Q (p.1,z)) (ha p.1 p.2)⟩
        · intro hz
          apply hn a x
          have ht : Tendsto (fun z => (a,z)) (𝓝 x) (𝓝 (a,x)) :=
            tendsto_const_nhds.prodMk_nhds tendsto_id
          exact (show g a =ᶠ[𝓝 x] f a from ht.eventually he').symm.trans hz)
    obtain ⟨c,K,hc,hK,hh⟩ := hcount
    refine ⟨c,K,hc,hK,?_⟩
    intro N R η hN hR hη hmesh t ht G e s hs
    apply hh N R η hN hR hη hmesh t ht G e s
    intro x hx
    have hbox : gridPoint (e x) ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => 1) :=
      ⟨fun i => (gridPoint_mem (e x) i).1,fun i => (gridPoint_mem (e x) i).2.le⟩
    exact (he t ht (gridPoint (e x)) hbox).self_of_nhds.trans_le (hs x hx)

end Q484.FourierCut
