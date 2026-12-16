import Q484.Curve.SmallLattice

namespace Q484.Curve
open Topology Filter

theorem openLogLattice {n : ℕ} {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    (log : G → Fin n → ℚ_[2]) (exp : (Fin n → ℚ_[2]) → G)
    (hl : ContinuousAt log 0) (hl0 : log 0 = 0)
    (he : ContinuousAt exp 0) (he0 : exp 0 = 0)
    (left : ∀ᶠ x in 𝓝 0, exp (log x) = x)
    (right : ∀ᶠ x in 𝓝 0, log (exp x) = x)
    (add : ∀ᶠ x in 𝓝 (0 : G × G), log (x.1 + x.2) = log x.1 + log x.2) :
    ∃ g : (Fin n → ℤ_[2]) →+ G, Function.Injective g ∧ g.range.index ≠ 0 := by
  have hs : Tendsto (fun x : G × G => x.1 + x.2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : G × G => x.1 + x.2) from continuous_fst.add continuous_snd).tendsto (0 : G × G)
  have h := add.and (hs.eventually left)
  change {x : G × G | log (x.1 + x.2) = log x.1 + log x.2 ∧
      exp (log (x.1 + x.2)) = x.1 + x.2} ∈ 𝓝 ((0 : G), (0 : G)) at h
  rw [nhds_prod_eq] at h
  obtain ⟨S,hS,T,hT,sub⟩ := Filter.mem_prod_iff.mp h
  have ht : Tendsto exp (𝓝 0) (𝓝 0) := he0 ▸ he.tendsto
  have hu : {x | log (exp x) = x} ∩ exp ⁻¹' (S ∩ T) ∈ 𝓝 0 :=
    inter_mem right (ht (inter_mem hS hT))
  obtain ⟨H,hH,⟨e⟩⟩ := smallLattice hu
  let g : (Fin n → ℤ_[2]) →+ G :=
    { toFun := fun a => exp (e a)
      map_zero' := by rw [map_zero]; exact he0
      map_add' := by
        intro a b
        have ha := hH (e a).property
        have hb := hH (e b).property
        obtain ⟨had,hinv⟩ := sub (show (exp (e a), exp (e b)) ∈ S ×ˢ T from
          ⟨ha.2.1,hb.2.2⟩)
        change exp (log (exp (e a) + exp (e b))) = exp (e a) + exp (e b) at hinv
        rw [had,ha.1,hb.1] at hinv
        rw [map_add]
        exact hinv }
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    apply e.injective
    apply Subtype.ext
    exact (hH (e a).property).1.symm.trans
      ((congrArg log hab).trans (hH (e b).property).1)
  · have ho : IsOpen (g.range : Set G) := by
      apply g.range.isOpen_of_mem_nhds (g := 0)
      have hn : (H : Set (Fin n → ℚ_[2])) ∈ 𝓝 (log 0) :=
        H.isOpen.mem_nhds (hl0.symm ▸ H.zero_mem)
      filter_upwards [left,hl.preimage_mem_nhds hn] with x hx hxH
      obtain ⟨a,ha⟩ := e.surjective ⟨log x,hxH⟩
      refine ⟨a, ?_⟩
      change exp (e a) = x
      rw [ha]
      exact hx
    let _ := g.range.quotient_finite_of_isOpen ho
    exact (Nat.card_pos (α := G ⧸ g.range)).ne'


set_option maxHeartbeats 600000 in
theorem openFlowLattice {n : ℕ} {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
    (hd : Module.finrank ℚ_[2] K = n)
    (exp : (Fin 1 → K) → G) (log : G → Fin 1 → K)
    (he : ContinuousAt exp 0) (he0 : exp 0 = 0)
    (hl : ContinuousAt log 0) (hl0 : log 0 = 0)
    (left : ∀ᶠ x in 𝓝 0, exp (log x) = x)
    (right : ∀ᶠ x in 𝓝 0, log (exp x) = x)
    (add : ∀ᶠ z : (Fin 1 → K) × (Fin 1 → K) in 𝓝 0,
      exp (z.1 + z.2) = exp z.1 + exp z.2) :
    ∃ g : (Fin n → ℤ_[2]) →+ G, Function.Injective g ∧ g.range.index ≠ 0 := by
  let e : (Fin 1 → K) ≃L[ℚ_[2]] (Fin n → ℚ_[2]) :=
    (LinearEquiv.ofFinrankEq (Fin 1 → K) (Fin n → ℚ_[2]) (by
      simp [Module.finrank_pi_fintype, hd]) : (Fin 1 → K) ≃ₗ[ℚ_[2]] (Fin n → ℚ_[2])).toContinuousLinearEquiv
  refine openLogLattice (e ∘ log) (exp ∘ e.symm) (e.continuous.continuousAt.comp hl)
    (by simp [hl0]) (ContinuousAt.comp (by rw [map_zero]; exact he)
      e.symm.continuous.continuousAt) (by simp [he0]) ?_ ?_ ?_
  · simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using left
  · have h : Tendsto e.symm (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using e.symm.continuous.tendsto 0
    filter_upwards [h.eventually right] with x hx
    simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using congrArg e hx
  · have ht : Tendsto log (𝓝 0) (𝓝 0) := by simpa only [hl0] using hl.tendsto
    have hf : Tendsto (@Prod.fst G G) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
    have hg : Tendsto (@Prod.snd G G) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    have hp : Tendsto (fun x : G × G => (log x.1, log x.2)) (𝓝 0) (𝓝 0) :=
      (ht.comp hf).prodMk_nhds (ht.comp hg)
    have hs : Tendsto (fun x : G × G => log x.1 + log x.2) (𝓝 0) (𝓝 0) := by
      simpa only [zero_add,Function.comp_def] using (ht.comp hf).add (ht.comp hg)
    filter_upwards [hf.eventually left,hg.eventually left,hp.eventually add,hs.eventually right]
      with x hx hy ha hr
    change exp (log x.1 + log x.2) = exp (log x.1) + exp (log x.2) at ha
    rw [ha,hx,hy] at hr
    simp only [Function.comp_apply,hr,map_add]

end Q484.Curve


