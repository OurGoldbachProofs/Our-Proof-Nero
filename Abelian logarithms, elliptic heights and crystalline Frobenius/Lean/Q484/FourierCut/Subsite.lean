import Q484.FourierCut.SiteGeometry

namespace Q484.FourierCut

theorem subsite {d : ℕ} (hd : 0 < d) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    {S : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : 3 * η ≤ Metric.infDist x Sᶜ)
    (hu : ∀ y ∈ S, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ)
    (f : (Fin d → ℝ) → ℝ) (hf : ∀ y ∈ S, η ≤ f y) :
    η < Metric.infDist x (siteDomain δ (fun _ : Fin 1 => {y | f y < η}))ᶜ ∧
      η ≤ f x := by
  have h : η < Metric.infDist x Sᶜ := lt_of_lt_of_le (by linarith) hx
  have hm : x ∈ S := by
    by_contra hn
    exact (hη.trans h).ne' (Metric.infDist_zero_of_mem (show x ∈ Sᶜ from hn))
  refine ⟨h.trans_le ?_, hf x hm⟩
  have hn : (siteDomain δ (fun _ : Fin 1 => {y | f y < η}))ᶜ.Nonempty := by
    refine ⟨0, fun h0 => hδ.not_ge (h0.1 ⟨0, hd⟩).1⟩
  apply (Metric.le_infDist hn).mpr
  intro y hy
  apply Metric.infDist_le_dist_of_mem
  exact fun hys => hy ⟨hu y hys, fun _ => (hf y hys).not_gt⟩

end Q484.FourierCut
