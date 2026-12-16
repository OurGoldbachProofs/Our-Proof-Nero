import Q484.Tubes.Line
import Q484.Tubes.Split

namespace Q484.Tubes

open Filter Topology

/-- Choose linear coordinates in which the last coordinate slice at the
given point carries a nonzero germ. -/
theorem exists_nonzero_direction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {g : ℕ} (hd : Module.finrank ℂ V = g + 1)
    {f : V → ℂ} {x : V} (hf : AnalyticAt ℂ f x) (hne : ¬ f =ᶠ[𝓝 x] 0) :
    ∃ e : V ≃L[ℂ] ((Fin g → ℂ) × ℂ),
      ¬ (fun z => f (e.symm ((e x).1, z))) =ᶠ[𝓝 (e x).2] 0 := by
  have hp : 0 < Module.finrank ℂ V := by rw [hd]; exact Nat.succ_pos _
  let _ : Nontrivial V := Module.finrank_pos_iff.mp hp
  obtain ⟨v, hv, hline⟩ := exists_nonzero_line hf hne
  obtain ⟨e, he⟩ := exists_split hd hv
  refine ⟨e, fun h => hline ?_⟩
  have ht : Tendsto (fun z : ℂ => (e x).2 + z) (𝓝 0) (𝓝 (e x).2) := by
    have hc : Continuous (fun z : ℂ => (e x).2 + z) := by fun_prop
    simpa only [add_zero] using hc.tendsto (0 : ℂ)
  change ∀ᶠ z in 𝓝 (e x).2, f (e.symm ((e x).1, z)) = 0 at h
  filter_upwards [ht.eventually h] with z hz
  have eq : x + z • v = e.symm ((e x).1, (e x).2 + z) := by
    apply e.injective
    rw [e.apply_symm_apply, map_add, map_smul, he]
    exact Prod.ext (by simp) (by simp)
  rw [eq]
  exact hz

end Q484.Tubes
